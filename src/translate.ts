// Translates the verified TypeScript subset into Dafny, used only as a proof
// target: the generated Dafny is never run or shipped.
//
// Soundness rests on this file: each construct is translated only if the
// Dafny model matches JS semantics exactly for the values the subset allows
// (integers within ±(2^53 − 1), booleans, readonly arrays, readonly records,
// tagged unions of readonly records).

import ts from "typescript";

export interface Problem {
  node: ts.Node;
  message: string;
}

/** A Dafny source range that came from one TS node. */
export interface Span {
  node: ts.Node;
  startLine: number;
  startCol: number;
  endLine: number;
  endCol: number;
  order: number;
}

export interface Translation {
  dafny: string;
  /** Selects the symbols of the file being proved, for Dafny's --filter-symbol. */
  filter: string;
  /** How many functions and constants that file has: Dafny must verify something if any. */
  obligations: number;
  spans: Span[];
  /** Prelude line number → explanation, for "precondition failed" errors. */
  preludeHints: Map<number, string>;
  preludeLines: number;
  /** Dafny type name → how to show it to the user. */
  typeNames: Map<string, string>;
  problems: Problem[];
}

const LIB_MODULE = "tsverify";
/** tsverify functions that build runtime checkers (`Checker<T>`). */
const CHECKER_BUILDERS = new Set(["intRange", "record", "union", "arrayOf", "optional", "literal"]);
const MAX_SAFE = 9007199254740991;
/**
 * The longest string every engine can make, in UTF-16 code units: V8 on
 * 32-bit builds (2^28 − 16). Hermes allows 2^28, V8 on 64-bit 2^29 − 24,
 * SpiderMonkey 2^30 − 2, JavaScriptCore 2^31 − 1. Longer throws RangeError.
 */
const MAX_STRING = 268435440;

/** `n < 10^k ==> |digits| <= k`, for every k a safe integer can need: lets proofs bound `${n}`. */
const DIGIT_BOUNDS = Array.from({ length: 17 }, (_, i) => `  ensures n < ${10n ** BigInt(i + 1)} ==> |r| <= ${i + 1}`).join("\n");
const RESULT = "result'";

// ---------------------------------------------------------------------------
// Prelude: Dafny models of the JS operations the subset allows. Each
// `requires` line is tagged (after `#`) with the message shown when it fails.
// Only the proved file's module is verified, so the prelude is trusted, like
// the rest of this file.

const PRELUDE = `// tsverify prelude
module TSV_Prelude {
const TSV_MAX: int := ${MAX_SAFE}
predicate TSV_Safe(x: int) { -TSV_MAX <= x <= TSV_MAX }
type JsArray<T> = s: seq<T> | |s| <= 4294967295
function TSV_Add(a: int, b: int): int
  requires TSV_Safe(a + b) # \`+\` may leave the safe integer range ±(2^53 − 1)
{ a + b }
function TSV_Sub(a: int, b: int): int
  requires TSV_Safe(a - b) # \`-\` may leave the safe integer range ±(2^53 − 1)
{ a - b }
function TSV_Mul(a: int, b: int): int
  requires TSV_Safe(a * b) # \`*\` may leave the safe integer range ±(2^53 − 1)
{ a * b }
lemma TSV_MulLe(x: int, y: int, z: int)
  requires x <= y && z >= 0
  ensures x * z <= y * z
{
  assert (y - x) * z >= 0;
}
// Called at each \`a * b\` with a's range as literals: then al * b and ah * b
// are linear, which the solver handles, unlike a * b itself.
lemma TSV_MulBetween(a: int, b: int, al: int, ah: int)
  requires al <= a <= ah # internal: a factor's range doesn't match its type
  ensures b >= 0 ==> al * b <= a * b <= ah * b
  ensures b < 0 ==> ah * b <= a * b <= al * b
{
  if b >= 0 { TSV_MulLe(al, a, b); TSV_MulLe(a, ah, b); } else { TSV_MulLe(al, a, -b); TSV_MulLe(a, ah, -b); }
}
function TSV_Div(a: int, b: int): int
  requires b != 0 # possible division by zero
  requires a % b == 0 # \`/\` may produce a fraction; use Math.floor(a / b) for integer division
{ a / b }
function TSV_FloorDiv(a: int, b: int): int
  requires b > 0 # Math.floor(a / b): divisor may be zero or negative (this prototype needs b > 0)
{ a / b }
function TSV_Mod(a: int, b: int): int
  requires b > 0 # \`%\`: divisor may be zero or negative (this prototype needs b > 0)
  requires a >= 0 # \`%\`: dividend may be negative (this prototype needs a >= 0)
{ a % b }
function TSV_Abs(a: int): int { if a < 0 then -a else a }
function TSV_Min(a: int, b: int): int { if a <= b then a else b }
function TSV_Max(a: int, b: int): int { if a >= b then a else b }
// \`T | undefined\`: TSV_None is \`undefined\`, TSV_Some(v) is v.
datatype TSV_Option<T> = TSV_None | TSV_Some(TSV_value: T)
// Arrays: appending past 2^32 − 1 elements throws in JS.
function TSV_Append<T>(a: JsArray<T>, b: JsArray<T>): JsArray<T>
  requires |a| + |b| <= 4294967295 # the array may get longer than 2^32 − 1 elements, which throws
{ a + b }
function TSV_Set<T>(a: JsArray<T>, i: int, v: T): JsArray<T>
  requires 0 <= i < |a| # index may be out of range (JS would grow the array instead, leaving holes)
{ a[i := v] }
function TSV_ArrSlice<T>(a: JsArray<T>, i: int, j: int): JsArray<T>
  requires 0 <= i <= j <= |a| # slice(start, end) needs 0 <= start <= end <= length (JS clamps, and counts negative indexes from the end)
{ a[i..j] }
// Callbacks. A callback written in verified code becomes a lambda over the
// element's index, \`i requires 0 <= i < |a| => var x: T := a[i]; body\`, so
// its body is proved for each element, knowing which element it is. JS calls
// the callback once per element, in order; callbacks are pure expressions,
// so order and short-circuiting don't change the result.
// Quantifiers over elements trigger on \`a[i]\`, a term that code reading an
// element mentions, rather than on the callback applied to \`i\`.
// filter keeps the indices where p holds; the result is \`seq(|ix|, k => a[ix[k]])\`.
function TSV_FilterIdx<T>(a: seq<T>, p: int --> bool, n: int): (ix: seq<int>)
  requires 0 <= n <= |a|
  requires forall i :: 0 <= i < n ==> p.requires(i)
  ensures |ix| <= n
  ensures forall k :: 0 <= k < |ix| ==> 0 <= ix[k] < n && p(ix[k])
  decreases n
{
  if n == 0 then [] else
    var ix := TSV_FilterIdx(a, p, n - 1);
    if p(n - 1) then ix + [n - 1] else ix
}
predicate TSV_AllOf<T>(a: seq<T>, p: int --> bool)
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
{ forall i {:trigger a[i]} {:trigger p(i)} :: 0 <= i < |a| ==> p(i) }
predicate TSV_AnyOf<T>(a: seq<T>, p: int --> bool)
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
{ exists i {:trigger a[i]} {:trigger p(i)} :: 0 <= i < |a| && p(i) }
function TSV_FindFrom<T>(a: seq<T>, p: int --> bool, n: int): (r: TSV_Option<T>)
  requires 0 <= n <= |a|
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
  ensures r.TSV_Some? ==> exists i :: n <= i < |a| && p(i) && a[i] == r.TSV_value
  ensures r.TSV_None? ==> forall i {:trigger a[i]} {:trigger p(i)} :: n <= i < |a| ==> !p(i)
  decreases |a| - n
{ if n == |a| then TSV_None else if p(n) then TSV_Some(a[n]) else TSV_FindFrom(a, p, n + 1) }
function TSV_Find<T>(a: seq<T>, p: int --> bool): (r: TSV_Option<T>)
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
  ensures r.TSV_Some? ==> exists i :: 0 <= i < |a| && p(i) && a[i] == r.TSV_value
  ensures r.TSV_None? ==> forall i {:trigger a[i]} {:trigger p(i)} :: 0 <= i < |a| ==> !p(i)
{ TSV_FindFrom(a, p, 0) }
// tsverify's \`findIndex(xs, p)\`: the first index where p holds, or \`undefined\`.
function TSV_FindIndexFrom<T>(a: seq<T>, p: int --> bool, n: int): (r: TSV_Option<int>)
  requires 0 <= n <= |a|
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
  ensures r.TSV_Some? ==> n <= r.TSV_value < |a| && p(r.TSV_value)
  ensures r.TSV_Some? ==> forall i {:trigger a[i]} {:trigger p(i)} :: n <= i < r.TSV_value ==> !p(i)
  ensures r.TSV_None? ==> forall i {:trigger a[i]} {:trigger p(i)} :: n <= i < |a| ==> !p(i)
  decreases |a| - n
{ if n == |a| then TSV_None else if p(n) then TSV_Some(n) else TSV_FindIndexFrom(a, p, n + 1) }
function TSV_FindIndex<T>(a: seq<T>, p: int --> bool): (r: TSV_Option<int>)
  requires forall i :: 0 <= i < |a| ==> p.requires(i)
  ensures r.TSV_Some? ==> 0 <= r.TSV_value < |a| && p(r.TSV_value)
  ensures r.TSV_Some? ==> forall i {:trigger a[i]} {:trigger p(i)} :: 0 <= i < r.TSV_value ==> !p(i)
  ensures r.TSV_None? ==> forall i {:trigger a[i]} {:trigger p(i)} :: 0 <= i < |a| ==> !p(i)
{ TSV_FindIndexFrom(a, p, 0) }
// tsverify's \`indexOf(xs, v, from?)\` and \`lastIndexOf(xs, v)\` on arrays of
// integers, strings and booleans, which JS compares by value as Dafny does.
function TSV_ArrIndexOf<T(==)>(a: seq<T>, v: T, from: int): (r: TSV_Option<int>)
  requires 0 <= from <= |a| # indexOf: \`from\` must be proved 0 <= from <= xs.length (JS clamps it, and counts negative values from the end)
  ensures r.TSV_Some? ==> from <= r.TSV_value < |a| && a[r.TSV_value] == v
  ensures r.TSV_Some? ==> forall k {:trigger a[k]} :: from <= k < r.TSV_value ==> a[k] != v
  ensures r.TSV_None? ==> forall k {:trigger a[k]} :: from <= k < |a| ==> a[k] != v
  decreases |a| - from
{ if from == |a| then TSV_None else if a[from] == v then TSV_Some(from) else TSV_ArrIndexOf(a, v, from + 1) }
function TSV_ArrLastIndexOfUpTo<T(==)>(a: seq<T>, v: T, n: int): (r: TSV_Option<int>)
  requires 0 <= n <= |a|
  ensures r.TSV_Some? ==> 0 <= r.TSV_value < n && a[r.TSV_value] == v
  ensures r.TSV_Some? ==> forall k {:trigger a[k]} :: r.TSV_value < k < n ==> a[k] != v
  ensures r.TSV_None? ==> forall k {:trigger a[k]} :: 0 <= k < n ==> a[k] != v
  decreases n
{ if n == 0 then TSV_None else if a[n - 1] == v then TSV_Some(n - 1) else TSV_ArrLastIndexOfUpTo(a, v, n - 1) }
function TSV_ArrLastIndexOf<T(==)>(a: seq<T>, v: T): (r: TSV_Option<int>)
  ensures r.TSV_Some? ==> 0 <= r.TSV_value < |a| && a[r.TSV_value] == v
  ensures r.TSV_Some? ==> forall k {:trigger a[k]} :: r.TSV_value < k < |a| ==> a[k] != v
  ensures r.TSV_None? ==> forall k {:trigger a[k]} :: 0 <= k < |a| ==> a[k] != v
{ TSV_ArrLastIndexOfUpTo(a, v, |a|) }
// reduce with a start value: the callback is proved for every accumulator of its type.
function TSV_FoldUpTo<A(!new), T>(a: seq<T>, f: (A, int) --> A, init: A, n: int): A
  requires 0 <= n <= |a|
  requires forall acc: A, i :: 0 <= i < |a| ==> f.requires(acc, i)
  decreases n
{ if n == 0 then init else f(TSV_FoldUpTo(a, f, init, n - 1), n - 1) }
function TSV_Reduce<A(!new), T>(a: seq<T>, f: (A, int) --> A, init: A): A
  requires forall acc: A, i :: 0 <= i < |a| ==> f.requires(acc, i)
{ TSV_FoldUpTo(a, f, init, |a|) }
// toSorted(cmp): JS fixes the order only for a "consistent comparator"
// (ECMAScript, SortCompare). These two conditions imply the spec's list:
// opposite signs for swapped arguments (so cmp(a, a) == 0 and \`=\` is
// symmetric) and a transitive \`<=\`. They are proved for every value of the
// element type, not just the array's. JS's sort is stable, and a stable sort
// by a consistent comparator has one result: the stable insertion sort below.
function TSV_Sgn(v: int): int { if v < 0 then -1 else if v > 0 then 1 else 0 }
ghost predicate TSV_Consistent<T(!new)>(cmp: (T, T) -> int) {
  (forall x, y :: TSV_Sgn(cmp(x, y)) == -TSV_Sgn(cmp(y, x))) &&
  (forall x, y, z :: cmp(x, y) <= 0 && cmp(y, z) <= 0 ==> cmp(x, z) <= 0)
}
ghost predicate TSV_SortedBy<T>(cmp: (T, T) -> int, s: seq<T>) {
  forall i {:trigger s[i]} :: 0 <= i < |s| - 1 ==> cmp(s[i], s[i + 1]) <= 0
}
// Stable: x goes before the first element greater than it, after equal ones.
function TSV_Insert<T(!new)>(cmp: (T, T) -> int, x: T, s: seq<T>): (r: seq<T>)
  requires TSV_Consistent(cmp)
  requires TSV_SortedBy(cmp, s)
  ensures |r| == |s| + 1 && multiset(r) == multiset(s) + multiset{x}
  ensures TSV_SortedBy(cmp, r)
  ensures r[0] == x || (|s| > 0 && r[0] == s[0])
{
  if |s| == 0 then [x]
  else if cmp(s[0], x) > 0 then
    assert cmp(x, s[0]) < 0 by { assert TSV_Sgn(cmp(x, s[0])) == -TSV_Sgn(cmp(s[0], x)); }
    [x] + s
  else
    var rest := TSV_Insert(cmp, x, s[1..]);
    assert multiset(s) == multiset{s[0]} + multiset(s[1..]) by { assert s == [s[0]] + s[1..]; }
    [s[0]] + rest
}
function TSV_SortBy<T(!new)>(a: seq<T>, cmp: (T, T) -> int): (r: seq<T>)
  requires TSV_Consistent(cmp) # toSorted: the comparator may not be consistent, and JS then leaves the order to the engine; it must give compare(a, b) and compare(b, a) opposite signs (0 for equal), and be transitive: compare(a, b) <= 0 and compare(b, c) <= 0 must give compare(a, c) <= 0, for every pair of values of the element type
  ensures |r| == |a| && multiset(r) == multiset(a)
  ensures TSV_SortedBy(cmp, r)
{
  if |a| == 0 then []
  else
    assert a == a[..|a| - 1] + [a[|a| - 1]];
    TSV_Insert(cmp, a[|a| - 1], TSV_SortBy(a[..|a| - 1], cmp))
}
// Strings are sequences of UTF-16 code units, as JS \`length\` and indexes count them.
const TSV_MAX_STRING: int := ${MAX_STRING}
type TSV_Unit = x: int | 0 <= x <= 65535
type JsString = s: seq<TSV_Unit> | |s| <= TSV_MAX_STRING
function TSV_Concat(a: JsString, b: JsString): JsString
  requires |a| + |b| <= TSV_MAX_STRING # string \`+\` may make a string longer than ${MAX_STRING} code units (the smallest engine limit), which throws
{ a + b }
// UTF-16 stores a character past U+FFFF as two code units, a high surrogate
// (D800–DBFF) then a low one (DC00–DFFF). Cutting at k between them leaves
// half a character on each side, which renders as garbage.
predicate TSV_SplitsPair(s: JsString, k: int) {
  0 < k < |s| && 0xD800 <= s[k - 1] <= 0xDBFF && 0xDC00 <= s[k] <= 0xDFFF
}
function TSV_At(s: JsString, i: int): JsString
  requires 0 <= i < |s| # string index may be out of range (JS gives \`undefined\`)
  requires !TSV_SplitsPair(s, i) && !TSV_SplitsPair(s, i + 1) # \`s[i]\` may be half a character: an emoji or other character past U+FFFF is two code units (a surrogate pair); check \`isCharBoundary(s, i)\` and \`isCharBoundary(s, i + 1)\` from "tsverify", or compare \`s[i]\` with \`===\`
{ s[i..i + 1] }
// \`s[i] === t\`: comparing half a character makes no new string, so any index in range will do.
function TSV_UnitAt(s: JsString, i: int): JsString
  requires 0 <= i < |s| # string index may be out of range (JS gives \`undefined\`)
{ s[i..i + 1] }
function TSV_CodeAt(s: JsString, i: int): TSV_Unit
  requires 0 <= i < |s| # charCodeAt: index may be out of range (JS gives NaN)
{ s[i] }
function TSV_Slice(s: JsString, i: int, j: int): JsString
  requires 0 <= i <= j <= |s| # slice(start, end) needs 0 <= start <= end <= length (JS clamps, and counts negative indexes from the end)
  requires !TSV_SplitsPair(s, i) && !TSV_SplitsPair(s, j) # slice may cut a character in half: an emoji or other character past U+FFFF is two code units (a surrogate pair); check \`isCharBoundary(s, k)\` from "tsverify" for start and end
{ s[i..j] }
predicate TSV_StartsWith(s: JsString, t: JsString) { |t| <= |s| && s[..|t|] == t }
predicate TSV_EndsWith(s: JsString, t: JsString) { |t| <= |s| && s[|s| - |t|..] == t }
predicate TSV_OccursAt(s: JsString, t: JsString, k: int) { 0 <= k && k + |t| <= |s| && s[k..k + |t|] == t }
// JS indexOf: the first position where t occurs, or -1. The subset never shows
// the -1: \`includes\` uses it, and tsverify's \`indexOf\` wraps it in TSV_IndexOfOpt.
function TSV_IndexOf(s: JsString, t: JsString, from: nat): (r: int)
  decreases |s| - from
  ensures -1 <= r <= |s|
  ensures r >= 0 ==> from <= r && TSV_OccursAt(s, t, r)
  ensures r >= 0 ==> forall k :: from <= k < r ==> !TSV_OccursAt(s, t, k)
  ensures r == -1 ==> forall k :: from <= k ==> !TSV_OccursAt(s, t, k)
{
  if from + |t| > |s| then -1
  else if TSV_OccursAt(s, t, from) then from
  else TSV_IndexOf(s, t, from + 1)
}
// tsverify's \`indexOf(s, t, from?)\`: the first position at or after \`from\` where t occurs, or \`undefined\`.
function TSV_IndexOfOpt(s: JsString, t: JsString, from: int): (r: TSV_Option<int>)
  requires 0 <= from <= |s| # indexOf: \`from\` must be proved 0 <= from <= s.length (JS clamps it)
  ensures r.TSV_Some? ==> from <= r.TSV_value && TSV_OccursAt(s, t, r.TSV_value)
  ensures r.TSV_Some? ==> forall k :: from <= k < r.TSV_value ==> !TSV_OccursAt(s, t, k)
  ensures r.TSV_None? ==> forall k :: from <= k ==> !TSV_OccursAt(s, t, k)
  // The same for one code unit, in terms of \`s[k]\`, which is how contracts read it.
  ensures |t| == 1 && r.TSV_Some? ==> s[r.TSV_value] == t[0] && forall k {:trigger s[k]} :: from <= k < r.TSV_value ==> s[k] != t[0]
  ensures |t| == 1 && r.TSV_None? ==> forall k {:trigger s[k]} :: from <= k < |s| ==> s[k] != t[0]
{
  assert |t| == 1 ==> forall k {:trigger s[k]} :: 0 <= k < |s| ==> (TSV_OccursAt(s, t, k) <==> s[k] == t[0]);
  var i := TSV_IndexOf(s, t, from); if i < 0 then TSV_None else TSV_Some(i)
}
// JS lastIndexOf: the last position where t occurs at or before k, or -1.
function TSV_LastIndexOfFrom(s: JsString, t: JsString, k: int): (r: int)
  requires k <= |s| - |t|
  decreases k + 1
  ensures -1 <= r && (r >= 0 ==> r <= k)
  ensures r >= 0 ==> TSV_OccursAt(s, t, r)
  ensures forall j :: r < j <= k ==> !TSV_OccursAt(s, t, j)
{
  if k < 0 then -1
  else if TSV_OccursAt(s, t, k) then k
  else TSV_LastIndexOfFrom(s, t, k - 1)
}
// tsverify's \`lastIndexOf(s, t)\`: the last position where t occurs, or \`undefined\`.
function TSV_LastIndexOfOpt(s: JsString, t: JsString): (r: TSV_Option<int>)
  ensures r.TSV_Some? ==> 0 <= r.TSV_value && TSV_OccursAt(s, t, r.TSV_value)
  ensures r.TSV_Some? ==> forall k :: r.TSV_value < k ==> !TSV_OccursAt(s, t, k)
  ensures r.TSV_None? ==> forall k :: !TSV_OccursAt(s, t, k)
  ensures |t| == 1 && r.TSV_Some? ==> s[r.TSV_value] == t[0] && forall k {:trigger s[k]} :: r.TSV_value < k < |s| ==> s[k] != t[0]
  ensures |t| == 1 && r.TSV_None? ==> forall k {:trigger s[k]} :: 0 <= k < |s| ==> s[k] != t[0]
{
  assert |t| == 1 ==> forall k {:trigger s[k]} :: 0 <= k < |s| ==> (TSV_OccursAt(s, t, k) <==> s[k] == t[0]);
  var i := TSV_LastIndexOfFrom(s, t, |s| - |t|); if i < 0 then TSV_None else TSV_Some(i)
}
// \`\${n}\` for an integer: its decimal digits (JS writes no exponent below 10^21, and "0" for -0).
function TSV_NatStr(n: nat): (r: seq<TSV_Unit>)
  decreases n
  ensures 1 <= |r|
${DIGIT_BOUNDS}
{ if n < 10 then [48 + n] else TSV_NatStr(n / 10) + [48 + n % 10] }
function TSV_IntStr(n: int): (r: JsString)
  requires TSV_Safe(n)
  ensures |r| <= 17
{ if n < 0 then [45] + TSV_NatStr(-n) else TSV_NatStr(n) }
function TSV_BoolStr(b: bool): JsString { if b then [116, 114, 117, 101] else [102, 97, 108, 115, 101] }
// \`a.join(sep)\`: the elements with sep between them. The length bound is in
// terms of the longest element, so a check that bounds every element and
// the count (\`|a| <= 100\`, \`|a[i]| <= 50\`) proves it with no further hints.
function TSV_JoinRaw(a: seq<JsString>, sep: JsString): seq<TSV_Unit>
  decreases |a|
{ if |a| == 0 then [] else if |a| == 1 then a[0] else a[0] + sep + TSV_JoinRaw(a[1..], sep) }
function TSV_MaxLen(a: seq<JsString>): (m: int)
  ensures 0 <= m && forall i {:trigger a[i]} :: 0 <= i < |a| ==> |a[i]| <= m
  ensures |a| == 0 ==> m == 0
  ensures |a| > 0 ==> exists i {:trigger a[i]} :: 0 <= i < |a| && |a[i]| == m
  decreases |a|
{
  if |a| == 0 then 0
  else
    var m := TSV_MaxLen(a[1..]);
    assert forall i :: 1 <= i < |a| ==> a[i] == a[1..][i - 1];
    if |a[0]| >= m then |a[0]| else m
}
lemma TSV_JoinBound(a: seq<JsString>, sep: JsString, B: int)
  requires B >= 0 && forall i :: 0 <= i < |a| ==> |a[i]| <= B
  ensures |TSV_JoinRaw(a, sep)| <= |a| * (B + |sep|)
  decreases |a|
{
  if |a| >= 2 {
    assert forall i :: 0 <= i < |a[1..]| ==> a[1..][i] == a[i + 1];
    TSV_JoinBound(a[1..], sep, B);
    assert |a| * (B + |sep|) == (|a| - 1) * (B + |sep|) + (B + |sep|);
  }
}
function TSV_Join(a: seq<JsString>, sep: JsString): JsString
  requires |a| * (TSV_MaxLen(a) + |sep|) <= TSV_MAX_STRING # join may make a string longer than ${MAX_STRING} code units (the smallest engine limit), which throws: bound the array's length and its elements' lengths
{
  TSV_JoinBound(a, sep, TSV_MaxLen(a));
  TSV_JoinRaw(a, sep)
}
// \`s.padStart(n, fill)\`: fill repeated and cut to n - |s| code units, then s.
// The cut is after (n - |s|) % |fill| units of the last copy of fill.
function TSV_Fill(fill: JsString, k: int): (r: seq<TSV_Unit>)
  requires |fill| > 0 && k >= 0
  ensures |r| == k
{ seq(k, i requires 0 <= i < k => fill[i % |fill|]) }
predicate TSV_Pads(s: JsString, n: int, fill: JsString) { n > |s| && |fill| > 0 }
function TSV_PadStart(s: JsString, n: int, fill: JsString): JsString
  requires TSV_Pads(s, n, fill) ==> n <= TSV_MAX_STRING # padStart may make a string longer than ${MAX_STRING} code units (the smallest engine limit), which throws
  requires TSV_Pads(s, n, fill) ==> !TSV_SplitsPair(fill, (n - |s|) % |fill|) # padStart may cut the fill in the middle of a character: an emoji or other character past U+FFFF is two code units (a surrogate pair); use a fill of plain characters, like " " or "0"
{ if TSV_Pads(s, n, fill) then TSV_Fill(fill, n - |s|) + s else s }
function TSV_PadEnd(s: JsString, n: int, fill: JsString): JsString
  requires TSV_Pads(s, n, fill) ==> n <= TSV_MAX_STRING # padEnd may make a string longer than ${MAX_STRING} code units (the smallest engine limit), which throws
  requires TSV_Pads(s, n, fill) ==> !TSV_SplitsPair(fill, (n - |s|) % |fill|) # padEnd may cut the fill in the middle of a character: an emoji or other character past U+FFFF is two code units (a surrogate pair); use a fill of plain characters, like " " or "0"
{ if TSV_Pads(s, n, fill) then s + TSV_Fill(fill, n - |s|) else s }
}
// end prelude
`;

/** The prelude on its own, for proving it: runs only prove the file's module, so they trust it. */
export function preludeDafny(): string {
  return buildPrelude().text;
}

function buildPrelude(): { text: string; hints: Map<number, string>; lines: number } {
  const hints = new Map<number, string>();
  const out: string[] = [];
  PRELUDE.split("\n").forEach((line, i) => {
    const at = line.indexOf(" # ");
    if (at >= 0) {
      hints.set(i + 1, line.slice(at + 3));
      out.push(line.slice(0, at));
    } else {
      out.push(line);
    }
  });
  return { text: out.join("\n"), hints, lines: out.length - 1 };
}

// ---------------------------------------------------------------------------
// Markers: every translated node is wrapped in invisible markers so that,
// after stripping them, each Dafny position maps back to the innermost TS node.

const OPEN = "\u0001";
const MID = "\u0002";
const CLOSE = "\u0003";

export function stripMarkers(
  text: string,
  nodes: ts.Node[],
): { clean: string; spans: Span[] } {
  let clean = "";
  let line = 1;
  let col = 1;
  let order = 0;
  const stack: { id: number; line: number; col: number; order: number }[] = [];
  const spans: Span[] = [];
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === OPEN) {
      const mid = text.indexOf(MID, i);
      stack.push({ id: Number(text.slice(i + 1, mid)), line, col, order: order++ });
      i = mid;
    } else if (ch === CLOSE) {
      const open = stack.pop()!;
      spans.push({
        node: nodes[open.id]!,
        startLine: open.line,
        startCol: open.col,
        endLine: line,
        endCol: col,
        order: open.order,
      });
    } else {
      clean += ch;
      if (ch === "\n") {
        line++;
        col = 1;
      } else {
        col++;
      }
    }
  }
  return { clean, spans };
}

/** The innermost span containing a Dafny position (1-based line and column). */
export function nodeAt(spans: Span[], line: number, col: number): ts.Node | undefined {
  const before = (l1: number, c1: number, l2: number, c2: number) =>
    l1 < l2 || (l1 === l2 && c1 <= c2);
  let best: Span | undefined;
  for (const s of spans) {
    if (!before(s.startLine, s.startCol, line, col)) continue;
    if (!before(line, col, s.endLine, s.endCol)) continue;
    if (!best || s.order > best.order) best = s;
  }
  return best?.node;
}

// ---------------------------------------------------------------------------

class Unsupported extends Error {
  readonly node: ts.Node;
  constructor(node: ts.Node, message: string) {
    super(message);
    this.node = node;
  }
}

const DAFNY_KEYWORDS = new Set(
  `abstract allocated as assert assume bool break by calc case char class codatatype
  colemma const constructor continue datatype decreases default else ensures exists
  expect export extends false forall fresh function ghost if imap import in include int
  invariant is iset iterator label lemma map match method modifies modify module multiset
  nameonly nat new newtype null object old opaque opened ORDINAL predicate print reads
  real refines requires return returns reveal reveals seq set static string then this to
  trait true twostate type unchanged var while witness yield yields`.split(/\s+/),
);

/** TS identifiers never contain `'`, so `v'…` cannot collide with a user name. */
function dafnyName(name: string): string {
  if (DAFNY_KEYWORDS.has(name) || name.startsWith("_") || name.includes("$") || name.startsWith("TSV_")) {
    return "v'" + name.replaceAll("$", "'S");
  }
  return name;
}

const PREDEFINED_INTS: Record<string, [number, number]> = {
  SafeInt: [-MAX_SAFE, MAX_SAFE],
  Nat: [0, MAX_SAFE],
};

interface FnInfo {
  decl: ts.FunctionDeclaration;
  name: string;
  /** Dafny module of the file declaring it. */
  module: string;
  mode: "function" | "method";
  isVoid: boolean;
  /** Declared return type, for wrapping results into `T | undefined`. */
  returnType: ts.Type | undefined;
  exported: boolean;
}

/** `const f = spec((x: T, ...): R => ...)`: exists only in contracts, so it may be recursive. */
interface SpecInfo {
  decl: ts.VariableDeclaration;
  arrow: ts.ArrowFunction;
  tsName: string;
  name: string;
  module: string;
  returnType: ts.Type;
}

/** A named readonly record type: `type R = { readonly a: A; ... }` or an interface. */
interface RecordInfo {
  module: string;
  /** Dafny datatype name inside its module. */
  local: string;
  /** Dafny datatype name, qualified by its module. */
  name: string;
  /** Dafny constructor name; `'` keeps it apart from every user name. */
  ctor: string;
  tsName: string;
  fields: Field[];
}

interface Field {
  ts: string;
  dafny: string;
  type: ts.Type;
}

/** `type U = | { readonly kind: "a"; ... } | { readonly kind: "b"; ... }`. */
interface UnionInfo {
  module: string;
  local: string;
  /** Dafny datatype name, qualified by its module. */
  name: string;
  tsName: string;
  /** The field whose string literal tells the variants apart. */
  tag: string;
  variants: VariantInfo[];
}

interface VariantInfo {
  union: UnionInfo;
  tag: string;
  /** Dafny constructor; its fields carry the same suffix, so variants never share one. */
  ctor: string;
  fields: Field[];
}

interface Ctx {
  spec: boolean;
  /** TS name → Dafny name (ensures' result parameter). */
  rename: Map<string, string>;
  allowMethodCall: boolean;
  fn: FnInfo;
  /** Inside a spec function, whose body JS never runs. */
  neverRuns?: boolean;
  /** Inside a callback (a Dafny lambda), where only functions can be called. */
  inCallback?: boolean;
}

/** Marks a \`for…of\` element name inside the loop's invariants, where it can't be used. */
const ELEMENT_IN_INVARIANT = "\u0000element";

/** Array methods that take a callback, and the parameters it may have. */
const CALLBACK_METHODS: Record<string, string[]> = {
  map: ["element", "index"],
  filter: ["element", "index"],
  some: ["element", "index"],
  every: ["element", "index"],
  find: ["element", "index"],
  findIndex: ["element", "index"],
  toSorted: ["a", "b"],
  reduce: ["accumulator", "element", "index"],
};

/**
 * Translates one verified file together with the verified files it imports.
 * Each file becomes a Dafny module; names from another file are qualified by
 * its module. Int range types are structural, so they share one module.
 */
export class Translator {
  private problems: Problem[] = [];
  private nodes: ts.Node[] = [];
  private intTypes = new Map<string, [number, number]>();
  /** String-literal unions (\`"km" | "mi"\`), by structural name: their strings, sorted. */
  private litTypes = new Map<string, string[]>();
  /** Number-literal unions with holes (\`0 | 90 | 180\`), by structural name. */
  private numLitTypes = new Map<string, number[]>();
  private typeNames = new Map<string, string>();
  /** TS type name in the current file (declared or imported) → Dafny type. */
  private aliases = new Map<string, string>();
  private fns = new Map<ts.Declaration, FnInfo>();
  private specs = new Map<ts.Declaration, SpecInfo>();
  /** Local name → name exported by the tsverify library, in the current file. */
  private libImports = new Map<string, string>();
  private tempCounter = 0;
  private exportedNames = new Set<string>();
  private modules = new Map<ts.SourceFile, string>();
  /** Type alias / interface declarations → qualified Dafny type. */
  private typeDecls = new Map<ts.Node, string>();
  /** Top-level constants → their file's Dafny module. */
  private consts = new Map<ts.Node, string>();
  private module = "";
  private obligations = 0;
  /** Local `T[]` variables: arrays verified code may change, never aliased. */
  private mutableArrays = new Set<ts.Node>();
  /** Records of the current file that a union names as variants → that union. */
  private namedVariants = new Map<ts.Node, ts.TypeAliasDeclaration>();
  /** Record types by declaration: the alias or interface, and its type literal. */
  private records = new Map<ts.Node, RecordInfo>();
  /** Variants by their type literal. */
  private variants = new Map<ts.Node, VariantInfo>();
  /** Records and unions by TS name, as `recordShape` reports them. */
  private shapes = new Map<string, RecordInfo | UnionInfo>();

  private sf!: ts.SourceFile;
  private readonly files: readonly ts.SourceFile[];
  private readonly checker: ts.TypeChecker;

  /** `files`: the imported verified files, each after its own imports, then the file to prove. */
  constructor(files: readonly ts.SourceFile[], checker: ts.TypeChecker) {
    this.files = files;
    this.checker = checker;
  }

  run(): Translation {
    const out: string[] = [];
    this.files.forEach((sf, i) => {
      const base = sf.fileName.split(/[\\/]/).pop()!.replace(/\.verified\.[mc]?ts$/, "").replace(/[^A-Za-z0-9]/g, "_");
      // `TSV_F<i>_` starts no other module's name, so it can select this one for --filter-symbol.
      const module = `TSV_F${i}_${base}`;
      const earlier = [...this.modules.values()];
      this.modules.set(sf, module);
      this.sf = sf;
      this.module = module;
      this.aliases = new Map();
      this.libImports = new Map();
      this.exportedNames = new Set();
      const imports = ["TSV_Prelude", "TSV_Ints"].map((m) => `import opened ${m}`).concat(earlier.map((m) => `import ${m}`));
      out.push(`module ${module} {\n${imports.join("\n")}\n${this.file().join("\n")}\n}`);
    });
    const types = [...this.intTypes].map(
      ([name, [lo, hi]]) => `type ${name} = x: int | ${lo} <= x <= ${hi} witness ${lo}`,
    );
    // A string-literal union is a set of strings: a subset of JsString, so its
    // values are strings to every string operation, as in JS.
    for (const [name, vals] of this.numLitTypes) {
      types.push(`type ${name} = x: int | ${vals.map((v) => `x == ${v}`).join(" || ")} witness ${vals[0]}`);
    }
    for (const [name, lits] of this.litTypes) {
      const cases = lits.map((l) => `s == ${this.stringLiteral(l)}`).join(" || ");
      types.push(`type ${name} = s: JsString | ${cases} witness ${this.stringLiteral(lits[0]!)}`);
    }
    const prelude = buildPrelude();
    const body = [`module TSV_Ints {`, "import opened TSV_Prelude", ...types, "}", "", ...out].join("\n");
    const { clean, spans } = stripMarkers(body, this.nodes);
    const offset = prelude.lines;
    for (const s of spans) {
      s.startLine += offset;
      s.endLine += offset;
    }
    return {
      dafny: prelude.text + clean + "\n",
      filter: `TSV_F${this.files.length - 1}_`,
      obligations: this.obligations,
      spans,
      preludeHints: prelude.hints,
      preludeLines: prelude.lines,
      typeNames: this.typeNames,
      problems: this.problems,
    };
  }

  /** `name`, as seen from the current file, of something declared in `module`. */
  private q(module: string, name: string): string {
    return module === this.module ? name : `${module}.${name}`;
  }

  /** The Dafny declarations of the current file. */
  private file(): string[] {
    const chunks: string[] = [];
    this.findNamedVariants();

    // Pass 1: imports, type aliases, function signatures.
    for (const st of this.sf.statements) {
      this.guard(() => {
        if (ts.isImportDeclaration(st)) return this.collectImport(st);
        if ((ts.isTypeAliasDeclaration(st) || ts.isInterfaceDeclaration(st)) && this.namedVariants.has(st)) return; // the union declares it
        if (ts.isTypeAliasDeclaration(st)) return chunks.push(this.typeAlias(st));
        if (ts.isInterfaceDeclaration(st)) return chunks.push(this.recordDecl(st, st.members));
        if (ts.isFunctionDeclaration(st)) return this.collectFunction(st);
        if (ts.isVariableStatement(st)) return this.collectSpecs(st);
        if (ts.isExportDeclaration(st)) {
          if (st.exportClause && ts.isNamedExports(st.exportClause)) {
            for (const el of st.exportClause.elements) this.exportedNames.add((el.propertyName ?? el.name).text);
          }
          return;
        }
        throw new Unsupported(st, `top-level \`${ts.SyntaxKind[st.kind]}\` is not in the verified subset`);
      });
    }
    const mine = [...this.fns.values()].filter((fi) => fi.module === this.module);
    for (const fi of mine) {
      if (this.exportedNames.has(fi.decl.name!.text)) fi.exported = true;
    }
    this.classifyFunctions();
    this.rejectRecursion(mine);

    // Pass 2: constants and function bodies.
    let consts = 0;
    for (const st of this.sf.statements) {
      this.guard(() => {
        if (!ts.isVariableStatement(st)) return;
        const spec = st.declarationList.declarations.map((d) => this.specs.get(d)).find((x) => x);
        const c = spec ? this.specDecl(spec) : this.isSpecStatement(st) ? "" : this.topConst(st);
        if (c) consts++;
        chunks.push(c);
      });
    }
    for (const fi of mine) {
      this.guard(() => chunks.push(this.functionDecl(fi)));
    }
    this.obligations = mine.length + consts;
    return chunks;
  }

  private guard(f: () => unknown): void {
    try {
      f();
    } catch (e) {
      if (e instanceof Unsupported) this.problems.push({ node: e.node, message: e.message });
      else throw e;
    }
  }

  private mark(node: ts.Node, s: string): string {
    const id = this.nodes.push(node) - 1;
    return `${OPEN}${id}${MID}${s}${CLOSE}`;
  }

  // ---- declarations -------------------------------------------------------

  private collectImport(st: ts.ImportDeclaration): void {
    const from = (st.moduleSpecifier as ts.StringLiteral).text;
    const bindings = st.importClause?.namedBindings;
    if (!bindings || !ts.isNamedImports(bindings) || st.importClause?.name) {
      throw new Unsupported(st, `use named imports: import { ... } from "${from}"`);
    }
    if (from === LIB_MODULE) {
      for (const el of bindings.elements) {
        this.libImports.set(el.name.text, (el.propertyName ?? el.name).text);
      }
      return;
    }
    const target = this.checker.getSymbolAtLocation(st.moduleSpecifier)?.valueDeclaration;
    if (!target || !ts.isSourceFile(target) || !this.modules.has(target)) {
      throw new Unsupported(st.moduleSpecifier, `verified code may only import from "${LIB_MODULE}" and other *.verified.ts files`);
    }
    // Types are looked up by name; functions and constants through their symbols.
    for (const el of bindings.elements) {
      let sym = this.checker.getSymbolAtLocation(el.name);
      if (sym && sym.flags & ts.SymbolFlags.Alias) sym = this.checker.getAliasedSymbol(sym);
      for (const d of sym?.declarations ?? []) {
        const t = this.typeDecls.get(d);
        if (t) this.aliases.set(el.name.text, t);
      }
    }
  }

  private typeAlias(st: ts.TypeAliasDeclaration): string {
    if (st.typeParameters) throw new Unsupported(st, "generic type aliases are not supported");
    if (ts.isTypeLiteralNode(st.type)) return this.recordDecl(st, st.type.members);
    if (ts.isUnionTypeNode(st.type) && st.type.types.some((t) => ts.isTypeLiteralNode(t) || this.namedRecord(t))) {
      return this.unionDecl(st, st.type);
    }
    const target = this.type(st.type);
    const rec = this.recordOf(this.checker.getTypeFromTypeNode(st.type));
    if (rec) this.records.set(st, rec);
    const name = dafnyName(st.name.text);
    this.aliases.set(st.name.text, name);
    this.typeDecls.set(st, `${this.module}.${name}`);
    if (target.startsWith("TSV_Option<") || this.optionalAliases.has(target)) {
      this.optionalAliases.add(name);
      this.optionalAliases.add(`${this.module}.${name}`);
    }
    this.typeNames.set(name, `${st.name.text} (${this.typeNames.get(target) ?? target})`);
    // Dafny reports the expanded type, so name the aliases next to the range.
    if (target.startsWith("Int_")) this.nameInt(target, st.name.text);
    if (target.startsWith("Lit_") || target.startsWith("Ints_")) {
      const lits = (this.litTypes.get(target)?.map((l) => JSON.stringify(l)) ?? this.numLitTypes.get(target)!.map(String)).join(" | ");
      const prev = this.typeNames.get(target);
      const names = prev?.includes(" (") ? `${prev.slice(0, prev.indexOf(" ("))} / ${st.name.text}` : st.name.text;
      this.typeNames.set(target, `${names} (${lits})`);
    }
    return this.mark(st, `type ${name} = ${target}`);
  }

  /**
   * `type R = { readonly a: A; ... }` or `interface R { readonly a: A; ... }`
   * becomes a Dafny datatype. Records are named and declared before use, so
   * they can't be recursive: a recursive type would admit a cyclic object
   * from an unverified caller, and a loop walking it would never end.
   */
  private recordDecl(
    st: ts.TypeAliasDeclaration | ts.InterfaceDeclaration,
    members: ts.NodeArray<ts.TypeElement>,
  ): string {
    if (st.typeParameters) throw new Unsupported(st, "generic record types are not supported");
    if (ts.isInterfaceDeclaration(st) && st.heritageClauses) {
      throw new Unsupported(st, "`extends` is not supported: list the fields");
    }
    const tsName = st.name.text;
    const name = dafnyName(tsName);
    const info: RecordInfo = { module: this.module, local: name, name: `${this.module}.${name}`, ctor: `Mk'${name}`, tsName, fields: [] };
    const fields: string[] = [];
    for (const m of members) {
      const f = this.recordField_(m, tsName);
      const field = dafnyName(f.name.text);
      fields.push(`${field}: ${this.type(f.type)}`);
      info.fields.push({ ts: f.name.text, dafny: field, type: this.checker.getTypeFromTypeNode(f.type) });
    }
    if (info.fields.length === 0) throw new Unsupported(st, "a record needs at least one field");
    this.records.set(st, info);
    if (ts.isTypeAliasDeclaration(st)) this.records.set(st.type, info);
    this.shapes.set(info.name, info);
    this.aliases.set(tsName, name);
    this.typeDecls.set(st, info.name);
    this.typeNames.set(name, tsName);
    return this.mark(st, `datatype ${name} = ${info.ctor}(${fields.join(", ")})`);
  }

  /**
   * `type Action = Inc | SetTo`: records of this file named in a union become
   * its variants (declared by the union, as subset types of it), so a `SetTo`
   * is an `Action` and a narrowed `Action` is a `SetTo`, as in TS.
   */
  private findNamedVariants(): void {
    this.namedVariants = new Map();
    for (const st of this.sf.statements) {
      if (!ts.isTypeAliasDeclaration(st) || !ts.isUnionTypeNode(st.type)) continue;
      for (const m of st.type.types) {
        const decl = this.namedRecord(m);
        if (!decl) continue;
        if (!this.hasTagField(decl)) continue; // stays a plain record; the union reports it
        if (this.namedVariants.has(decl)) continue; // the later union reports it
        this.namedVariants.set(decl, st);
        this.aliases.set(decl.name.text, dafnyName(decl.name.text));
      }
    }
  }

  /** Whether a record has a field of a string literal type, as a variant's tag. */
  private hasTagField(decl: ts.TypeAliasDeclaration | ts.InterfaceDeclaration): boolean {
    const members = ts.isInterfaceDeclaration(decl) ? decl.members : (decl.type as ts.TypeLiteralNode).members;
    return members.some((m) => ts.isPropertySignature(m) && !!m.type && ts.isLiteralTypeNode(m.type) && ts.isStringLiteral(m.type.literal));
  }

  /** The record declaration (in this file) a union member names, if it names one. */
  private namedRecord(m: ts.TypeNode): ts.TypeAliasDeclaration | ts.InterfaceDeclaration | undefined {
    if (!ts.isTypeReferenceNode(m) || !ts.isIdentifier(m.typeName) || m.typeArguments) return undefined;
    const decl = this.checker.getSymbolAtLocation(m.typeName)?.declarations?.[0];
    if (!decl || decl.getSourceFile() !== this.sf) return undefined;
    if (ts.isTypeAliasDeclaration(decl) && ts.isTypeLiteralNode(decl.type)) return decl;
    if (ts.isInterfaceDeclaration(decl)) return decl;
    return undefined;
  }

  /** Checks one field declaration of the record or union `owner`. */
  private recordField_(m: ts.TypeElement, owner: string | string[]): { name: ts.Identifier; type: ts.TypeNode } {
    if (!ts.isPropertySignature(m) || !ts.isIdentifier(m.name) || !m.type) {
      throw new Unsupported(m, "records may only have fields: `readonly name: Type`");
    }
    if (!m.modifiers?.some((x) => x.kind === ts.SyntaxKind.ReadonlyKeyword)) {
      throw new Unsupported(m, "record fields must be `readonly`");
    }
    if (m.questionToken) throw new Unsupported(m, "optional fields (`?:`) are not supported: use `readonly name: T | undefined`");
    const owners = typeof owner === "string" ? [owner] : owner;
    const self = (n: ts.Node): boolean =>
      (ts.isTypeReferenceNode(n) && ts.isIdentifier(n.typeName) && owners.includes(n.typeName.text)) || !!ts.forEachChild(n, self);
    if (self(m.type)) {
      throw new Unsupported(m.type, "recursive records are not in the subset: an unverified caller could pass a cycle");
    }
    return { name: m.name, type: m.type };
  }

  /**
   * A tagged union becomes a Dafny datatype with one constructor per variant.
   * The tag is the field every variant has with a different string literal
   * type; it has no Dafny field, since the constructor says which it is.
   */
  private unionDecl(st: ts.TypeAliasDeclaration, node: ts.UnionTypeNode): string {
    const tsName = st.name.text;
    const name = dafnyName(tsName);
    // Each variant: its fields, the nodes TS types point back to, and its name if it has one.
    const members = node.types.map((m) => {
      if (ts.isTypeLiteralNode(m)) return { members: m.members, keys: [m] as ts.Node[], decl: undefined };
      const decl = this.namedRecord(m);
      const owner = decl && this.namedVariants.get(decl);
      if (decl && owner && owner !== st) {
        throw new Unsupported(m, `\`${decl.name.text}\` is already a variant of \`${owner.name.text}\`; a record can be a variant of one union only`);
      }
      if (decl && !owner) {
        throw new Unsupported(m, `\`${decl.name.text}\` has no tag, so it can't be a variant: give it a field like \`readonly kind: "a"\``);
      }
      if (!decl || owner !== st) {
        throw new Unsupported(m, "a union's variants are records: written inline, or declared in this file with `type` or `interface`");
      }
      if (ts.isInterfaceDeclaration(decl)) {
        if (decl.typeParameters || decl.heritageClauses) throw new Unsupported(decl, "variant interfaces may not be generic or use `extends`");
        return { members: decl.members, keys: [decl] as ts.Node[], decl };
      }
      if (decl.typeParameters) throw new Unsupported(decl, "generic record types are not supported");
      return { members: (decl.type as ts.TypeLiteralNode).members, keys: [decl, decl.type] as ts.Node[], decl };
    });
    const tagValue = (m: (typeof members)[number], field: string): string | undefined => {
      for (const x of m.members) {
        if (!ts.isPropertySignature(x) || !ts.isIdentifier(x.name) || x.name.text !== field) continue;
        if (x.type && ts.isLiteralTypeNode(x.type) && ts.isStringLiteral(x.type.literal)) return x.type.literal.text;
      }
      return undefined;
    };
    const candidates = members[0]!.members.flatMap((x) => (ts.isPropertySignature(x) && ts.isIdentifier(x.name) ? [x.name.text] : []));
    const tag = candidates.find((f) => {
      const values = members.map((m) => tagValue(m, f));
      return values.every((v) => v !== undefined) && new Set(values).size === values.length;
    });
    if (!tag) {
      throw new Unsupported(node, "a union of records needs a tag: a field like `readonly kind: \"add\"` with a different string in each variant");
    }
    const info: UnionInfo = { module: this.module, local: name, name: `${this.module}.${name}`, tsName, tag, variants: [] };
    const ctors = members.map((m, i) => {
      const value = tagValue(m, tag)!;
      const suffix = /^[A-Za-z][A-Za-z0-9_]*$/.test(value) ? value : String(i);
      const v: VariantInfo = { union: info, tag: value, ctor: `${name}'${suffix}`, fields: [] };
      const params: string[] = [];
      for (const x of m.members) {
        const f = this.recordField_(x, m.decl ? [tsName, m.decl.name.text] : tsName);
        if (f.name.text === tag) continue;
        const field = `${dafnyName(f.name.text)}'${suffix}`;
        params.push(`${field}: ${this.type(f.type)}`);
        v.fields.push({ ts: f.name.text, dafny: field, type: this.checker.getTypeFromTypeNode(f.type) });
      }
      info.variants.push(v);
      for (const k of m.keys) this.variants.set(k, v);
      return params.length ? `${v.ctor}(${params.join(", ")})` : v.ctor;
    });
    this.shapes.set(info.name, info);
    this.aliases.set(tsName, name);
    this.typeDecls.set(st, info.name);
    this.typeNames.set(name, tsName);
    // A named variant is the union restricted to its constructor.
    const named = members.flatMap((m, i) => {
      if (!m.decl) return [];
      const vname = dafnyName(m.decl.name.text);
      this.typeDecls.set(m.decl, `${this.module}.${vname}`);
      this.typeNames.set(vname, m.decl.name.text);
      return [this.mark(m.decl, `type ${vname} = x: ${name} | x.${info.variants[i]!.ctor}? witness *`)];
    });
    return [this.mark(st, `datatype ${name} = ${ctors.join(" | ")}`), ...named].join("\n");
  }

  /** The variant a TS type is, if it is exactly one variant of one of this file's unions. */
  private variantOf(t: ts.Type): VariantInfo | undefined {
    for (const d of t.getSymbol()?.declarations ?? []) {
      const v = this.variants.get(d);
      if (v) return v;
    }
    return undefined;
  }

  /** The union a TS type is part of: the whole union, some of its variants, or one. */
  private unionOf(t: ts.Type): UnionInfo | undefined {
    const parts = t.isUnion() ? t.types.filter((x) => !(x.flags & ts.TypeFlags.Undefined)) : [t];
    const vs = parts.map((x) => this.variantOf(x));
    const u = vs[0]?.union;
    return u && vs.every((v) => v?.union === u) ? u : undefined;
  }

  /** The record a TS type stands for, if it is one of this file's records. */
  private recordOf(t: ts.Type): RecordInfo | undefined {
    for (const sym of [t.aliasSymbol, t.getSymbol()]) {
      for (const d of sym?.declarations ?? []) {
        const r = this.records.get(d);
        if (r) return r;
      }
    }
    return undefined;
  }

  /**
   * Which record a value of type `t` holds, through `T | undefined` and
   * arrays: "" for no record. TS is structural (a record with more fields, or
   * another record of the same shape, fits) but Dafny datatypes are not, so a
   * value may only flow into the same record type.
   */
  private recordShape(t: ts.Type, at: ts.Node): string {
    if (t.isUnion()) {
      const shapes = new Set(t.types.filter((x) => !(x.flags & ts.TypeFlags.Undefined)).map((x) => this.recordShape(x, at)));
      if (shapes.size > 1) throw new Unsupported(at, "a value here may be one of several record types, which is not supported");
      return [...shapes][0] ?? "";
    }
    if (this.checker.isArrayType(t)) {
      const el = this.checker.getTypeArguments(t as ts.TypeReference)[0];
      const inner = el ? this.recordShape(el, at) : "";
      return inner && `${inner}[]`;
    }
    const v = this.variantOf(t);
    if (v) return v.union.name;
    const r = this.recordOf(t);
    if (r) return r.name;
    if (t.flags & ts.TypeFlags.Object && !t.isIntersection() && t.getProperties().length > 0 && !t.getCallSignatures().length) {
      throw new Unsupported(at, `\`${this.checker.typeToString(t)}\` is not one of this file's record types: name it, \`type R = { readonly ... }\``);
    }
    return "";
  }

  /** A `recordShape` result as the user wrote it. */
  private showShape(shape: string): string {
    const base = shape.replace(/(\[\])+$/, "");
    const info = this.shapes.get(base);
    return info ? info.tsName + shape.slice(base.length) : shape;
  }

  private intType(node: ts.Node, lo: number, hi: number): string {
    for (const v of [lo, hi]) {
      if (!Number.isSafeInteger(v)) throw new Unsupported(node, `Int bound ${v} is not a safe integer`);
    }
    if (lo > hi) throw new Unsupported(node, `empty range Int<${lo}, ${hi}>`);
    const fmt = (n: number) => (n < 0 ? `m${-n}` : `${n}`);
    const name = `Int_${fmt(lo)}_${fmt(hi)}`;
    this.intTypes.set(name, [lo, hi]);
    if (!this.typeNames.has(name)) this.typeNames.set(name, `Int<${lo}, ${hi}>`);
    return name;
  }

  /** \`1 | 2 | 3\`: contiguous values are the Int range; others a subset of int with holes. */
  private numLitType(node: ts.Node, vals: readonly number[]): string {
    const sorted = [...new Set(vals)].sort((a, b) => a - b);
    const lo = sorted[0]!;
    const hi = sorted.at(-1)!;
    if (hi - lo + 1 === sorted.length) return this.intType(node, lo, hi);
    const fmt = (n: number) => (n < 0 ? `m${-n}` : `${n}`);
    const name = `Ints_${sorted.map(fmt).join("_")}`.slice(0, 60) + (sorted.length > 8 ? `_${sorted.length}` : "");
    this.numLitTypes.set(name, sorted);
    if (!this.typeNames.has(name)) this.typeNames.set(name, sorted.join(" | "));
    return name;
  }

  /** The Dafny type for a union of these string literals; the same set gives the same name. */
  private litType(lits: readonly string[]): string {
    const sorted = [...new Set(lits)].sort();
    const key = JSON.stringify(sorted);
    for (const [name, l] of this.litTypes) if (JSON.stringify(l) === key) return name;
    const readable = sorted.every((l) => /^[A-Za-z0-9]{1,12}$/.test(l)) && sorted.join("_").length <= 40;
    const name = readable ? `Lit_${sorted.join("_")}` : `Lit_${this.litTypes.size}`;
    this.litTypes.set(name, sorted);
    if (!this.typeNames.has(name)) this.typeNames.set(name, sorted.map((l) => JSON.stringify(l)).join(" | "));
    return name;
  }

  private intAliases = new Map<string, Set<string>>();
  /** Dafny names of type aliases that stand for `T | undefined`. */
  private optionalAliases = new Set<string>();

  /** Records `alias` as a name for an Int type, for error messages. */
  private nameInt(intName: string, alias: string): string {
    const names = this.intAliases.get(intName) ?? new Set<string>();
    names.add(alias);
    this.intAliases.set(intName, names);
    const [lo, hi] = this.intTypes.get(intName)!;
    this.typeNames.set(intName, `${[...names].join(" / ")} (Int<${lo}, ${hi}>)`);
    return intName;
  }

  private literalBound(node: ts.TypeNode): number {
    if (ts.isLiteralTypeNode(node)) {
      const lit = node.literal;
      if (ts.isNumericLiteral(lit)) return Number(lit.text);
      if (
        ts.isPrefixUnaryExpression(lit) &&
        lit.operator === ts.SyntaxKind.MinusToken &&
        ts.isNumericLiteral(lit.operand)
      ) {
        return -Number(lit.operand.text);
      }
    }
    throw new Unsupported(node, "Int bounds must be integer literals");
  }

  private type(node: ts.TypeNode): string {
    if (node.kind === ts.SyntaxKind.BooleanKeyword) return "bool";
    if (node.kind === ts.SyntaxKind.StringKeyword) return "JsString";
    if (node.kind === ts.SyntaxKind.NumberKeyword) {
      throw new Unsupported(node, "plain `number` is not allowed in verified code; use Int<Lo, Hi> (or SafeInt, Nat)");
    }
    if (ts.isParenthesizedTypeNode(node)) return this.type(node.type);
    if (ts.isUnionTypeNode(node)) {
      const rest = node.types.filter((t) => t.kind !== ts.SyntaxKind.UndefinedKeyword);
      // A union of string literals, however written (\`Unit | "ft"\`): by its meaning, not its syntax.
      const whole = this.checker.getTypeFromTypeNode(node);
      const strs = whole.isUnion() ? whole.types.filter((x) => !(x.flags & ts.TypeFlags.Undefined)) : [];
      // A union of number literals (\`0 | 90 | 180\`) is an Int range with holes.
      if (strs.length >= 2 && strs.every((x) => x.isNumberLiteral())) {
        const vals = strs.map((x) => (x as ts.NumberLiteralType).value);
        if (!vals.every((v) => Number.isSafeInteger(v))) throw new Unsupported(node, "number-literal unions must list safe integers");
        const name = this.numLitType(node, vals);
        return whole.isUnion() && strs.length === whole.types.length ? name : `TSV_Option<${name}>`;
      }
      if (strs.length >= 2 && strs.every((x) => x.isStringLiteral())) {
        const name = this.litType(strs.map((x) => (x as ts.StringLiteralType).value));
        return whole.isUnion() && strs.length === whole.types.length ? name : `TSV_Option<${name}>`;
      }
      if (rest.length !== 1 || node.types.length === rest.length) {
        throw new Unsupported(node, "unions are only supported as `T | undefined`");
      }
      const inner = this.type(rest[0]!);
      // `(T | undefined) | undefined` is the same type in TS.
      return inner.startsWith("TSV_Option<") || this.optionalAliases.has(inner) ? inner : `TSV_Option<${inner}>`;
    }
    if (ts.isTypeOperatorNode(node) && node.operator === ts.SyntaxKind.ReadonlyKeyword && ts.isArrayTypeNode(node.type)) {
      return `JsArray<${this.type(node.type.elementType)}>`;
    }
    if (ts.isArrayTypeNode(node)) {
      throw new Unsupported(node, "use `readonly T[]` here: only local variables may be a `T[]` that the function changes");
    }
    if (ts.isTypeLiteralNode(node)) {
      throw new Unsupported(node, "name the record type: `type R = { readonly ... }`");
    }
    if (ts.isFunctionTypeNode(node)) {
      throw new Unsupported(
        node,
        "functions can't be passed around in verified code: unverified code could pass one that throws or never returns; " +
          "write the callback where it is used, `xs.map((x) => ...)`",
      );
    }
    if (ts.isTypeReferenceNode(node) && ts.isIdentifier(node.typeName)) {
      const name = node.typeName.text;
      const lib = this.libImports.get(name);
      const args = node.typeArguments ?? [];
      if (lib === "Int" && args.length === 2) {
        return this.intType(node, this.literalBound(args[0]!), this.literalBound(args[1]!));
      }
      if (lib && lib in PREDEFINED_INTS) {
        const [lo, hi] = PREDEFINED_INTS[lib]!;
        return this.nameInt(this.intType(node, lo, hi), lib);
      }
      if (name === "ReadonlyArray" && args.length === 1) return `JsArray<${this.type(args[0]!)}>`;
      const alias = this.aliases.get(name);
      if (alias) return alias;
    }
    throw new Unsupported(node, `type \`${node.getText(this.sf)}\` is not in the verified subset`);
  }

  private collectFunction(decl: ts.FunctionDeclaration): void {
    if (!decl.name || !decl.body) throw new Unsupported(decl, "functions need a name and a body");
    if (decl.asteriskToken || decl.modifiers?.some((m) => m.kind === ts.SyntaxKind.AsyncKeyword)) {
      throw new Unsupported(decl, "async functions and generators are not supported");
    }
    if (decl.typeParameters) throw new Unsupported(decl, "generic functions are not supported yet");
    if (!decl.type) throw new Unsupported(decl.name, "verified functions need an explicit return type");
    const isVoid = decl.type.kind === ts.SyntaxKind.VoidKeyword;
    this.fns.set(decl, {
      decl,
      name: dafnyName(decl.name.text),
      module: this.module,
      mode: "function",
      isVoid,
      returnType: isVoid ? undefined : this.checker.getTypeFromTypeNode(decl.type),
      exported: !!decl.modifiers?.some((m) => m.kind === ts.SyntaxKind.ExportKeyword),
    });
  }

  private isSpecStatement(st: ts.VariableStatement): boolean {
    return st.declarationList.declarations.some((d) => !!d.initializer && this.libCall(d.initializer) === "spec");
  }

  /** Registers `const f = spec((x: T, ...): R => ...)`, before any contract that uses it. */
  private collectSpecs(st: ts.VariableStatement): void {
    if (!this.isSpecStatement(st)) return;
    const [d] = st.declarationList.declarations;
    if (!(st.declarationList.flags & ts.NodeFlags.Const) || st.declarationList.declarations.length !== 1 || !d || !ts.isIdentifier(d.name) || d.type) {
      throw new Unsupported(st, "declare one spec function at a time: `const f = spec((x: T): number => ...)`");
    }
    const arrow = this.oneArg(d.initializer as ts.CallExpression);
    if (!ts.isArrowFunction(arrow) || arrow.typeParameters || arrow.modifiers?.length) {
      throw new Unsupported(arrow, "`spec` takes an arrow function: `spec((x: T): number => ...)`");
    }
    if (!arrow.type) throw new Unsupported(arrow, "spec functions need an explicit return type: `(x: T): number => ...`");
    const returnType = this.checker.getTypeFromTypeNode(arrow.type);
    if (!this.isNumberish(returnType) && !this.isBoolish(returnType)) {
      throw new Unsupported(arrow.type, "spec functions return an integer or a boolean");
    }
    this.specs.set(d, { decl: d, arrow, tsName: d.name.text, name: dafnyName(d.name.text), module: this.module, returnType });
  }

  /**
   * A spec function becomes a Dafny `ghost function`. Its body is a contract:
   * exact math, and never run by JS, so it may call itself. Dafny proves that
   * it terminates; without that, `f(n) = f(n) + 1` would prove anything.
   */
  private specDecl(sp: SpecInfo): string {
    const { arrow } = sp;
    const params = arrow.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.questionToken || p.dotDotDotToken || !p.type) {
        throw new Unsupported(p, "parameters must be plain `name: Type`");
      }
      return `${dafnyName(p.name.text)}: ${this.specType(p.type)}`;
    });
    const fn: FnInfo = { decl: undefined!, name: sp.name, module: sp.module, mode: "function", isVoid: false, returnType: sp.returnType, exported: false };
    const c: Ctx = { spec: true, rename: new Map(), allowMethodCall: false, fn, neverRuns: true };
    const header = this.mark(sp.decl.name, `ghost function ${sp.name}(${params.join(", ")}): (${RESULT}: ${this.specType(arrow.type!)})`);
    if (!ts.isBlock(arrow.body)) {
      return `${header}\n{\n${this.coerce(this.expr(arrow.body, c), arrow.body, sp.returnType)}\n}\n`;
    }
    const stmts = arrow.body.statements;
    const n = this.contractCount(stmts);
    const clauses = this.contractClauses(stmts.slice(0, n), c, "spec");
    return `${header}\n${clauses.join("\n")}\n{\n${this.fnBody(stmts.slice(n), c, arrow.body)}\n}\n`;
  }

  /** The type of a spec function's parameter or result, where `number` is any integer. */
  private specType(node: ts.TypeNode): string {
    return node.kind === ts.SyntaxKind.NumberKeyword ? "int" : this.type(node);
  }

  private specFunction(callee: ts.Expression): SpecInfo | undefined {
    const decl = ts.isIdentifier(callee) ? this.symbolOf(callee)?.valueDeclaration : undefined;
    return decl && this.specs.get(decl);
  }

  /**
   * The condition of `requires`, `invariant` or `assert`: `cond`, which JS
   * evaluates (and ignores), or `() => cond`, which it doesn't.
   */
  private condition(call: ts.CallExpression, c: Ctx): string {
    const arg = this.oneArg(call);
    if (ts.isArrowFunction(arg)) {
      if (ts.isBlock(arg.body) || arg.parameters.length > 0) throw new Unsupported(arg, "write the condition as `() => condition`");
      return this.boolExpr(arg.body, c);
    }
    if (!c.neverRuns) this.checkEvaluated(arg);
    return this.boolExpr(arg, c);
  }

  /**
   * JS evaluates a contract that isn't in an arrow function, but not as it is
   * proved: `implies(a, b)` evaluates `b` even when `a` is false, and
   * `forall`, `exists` and spec functions return a stand-in value. So an index
   * or a call proved safe under one of those may still throw there.
   */
  private checkEvaluated(cond: ts.Expression): void {
    let standIn: string | undefined;
    let risky: ts.Node | undefined;
    const visit = (n: ts.Node): void => {
      if (ts.isCallExpression(n)) {
        const lib = this.libCall(n);
        const spec = this.specFunction(n.expression);
        if (lib === "forall" || lib === "exists" || lib === "implies" || spec) standIn ??= spec?.tsName ?? lib;
        if (lib === "forall" || lib === "exists") return; // never calls its argument
        if (this.userFunction(n.expression)) risky ??= n;
      }
      if (ts.isElementAccessExpression(n) && !this.harmlessRead(n)) risky ??= n;
      ts.forEachChild(n, visit);
    };
    visit(cond);
    if (standIn && risky) {
      throw new Unsupported(
        risky,
        "this may throw when JS evaluates the contract: " +
          (standIn === "implies" ? "`implies(a, b)` evaluates `b` even when `a` is false; " : `\`${standIn}(...)\` isn't computed there; `) +
          "write the condition as an arrow function, which never runs: `() => condition`",
      );
    }
  }

  /** Whether \`xs[i]\` can be \`undefined\` without anything throwing. */
  private harmlessRead(e: ts.ElementAccessExpression): boolean {
    const t = this.typeOf(e);
    if (this.isNumberish(t) || this.isBoolish(t)) return true;
    let n: ts.Node = e;
    while (ts.isParenthesizedExpression(n.parent)) n = n.parent;
    const p = n.parent;
    if (ts.isCallExpression(p) && p.expression !== n && this.specFunction(p.expression)) return true;
    return (
      ts.isBinaryExpression(p) &&
      (p.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || p.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken)
    );
  }

  /**
   * A function becomes a Dafny `function` (usable in contracts) if its body is
   * only `const`s, `if`s and `return`s and it calls no method-style function.
   * Anything with loops or mutation becomes a Dafny `method`.
   */
  private classifyFunctions(): void {
    for (const fi of this.fns.values()) {
      const body = this.bodyWithoutContracts(fi.decl);
      if (fi.isVoid || !body.every((s) => this.isFunctional(s))) fi.mode = "method";
    }
    let changed = true;
    while (changed) {
      changed = false;
      for (const fi of this.fns.values()) {
        if (fi.mode === "method") continue;
        if (this.callees(fi.decl.body!).some((c) => c.mode === "method")) {
          fi.mode = "method";
          changed = true;
        }
      }
    }
  }

  /**
   * Recursion, direct or mutual, is outside the subset: Dafny proves it
   * terminates, but not that it fits in the JS call stack, so a valid input
   * can still throw `RangeError: Maximum call stack size exceeded`.
   */
  private rejectRecursion(mine: FnInfo[]): void {
    const reaches = (from: FnInfo, to: FnInfo): boolean => {
      const seen = new Set<FnInfo>();
      const stack = [from];
      for (let fi = stack.pop(); fi; fi = stack.pop()) {
        if (fi === to) return true;
        if (seen.has(fi)) continue;
        seen.add(fi);
        stack.push(...this.callees(fi.decl.body!));
      }
      return false;
    };
    for (const fi of mine) {
      const visit = (n: ts.Node) => {
        if (ts.isCallExpression(n)) {
          const callee = this.userFunction(n.expression);
          if (callee && reaches(callee, fi)) {
            const name = (f: FnInfo) => f.decl.name!.text;
            const how = callee === fi ? `\`${name(fi)}\` calls itself` : `\`${name(callee)}\` calls back into \`${name(fi)}\``;
            this.problems.push({
              node: n,
              message:
                `${how}: recursion is not in the verified subset (it can overflow the JS call stack ` +
                "even when it terminates); use a loop",
            });
          }
        }
        ts.forEachChild(n, visit);
      };
      visit(fi.decl.body!);
    }
  }

  private isFunctional(s: ts.Statement): boolean {
    if (ts.isVariableStatement(s)) return (s.declarationList.flags & ts.NodeFlags.Const) !== 0;
    if (ts.isReturnStatement(s)) return true;
    if (ts.isBlock(s)) return s.statements.every((x) => this.isFunctional(x));
    if (ts.isIfStatement(s)) {
      return this.isFunctional(s.thenStatement) && (!s.elseStatement || this.isFunctional(s.elseStatement));
    }
    if (ts.isExpressionStatement(s)) return this.libCall(s.expression) === "assert";
    return false;
  }

  private callees(node: ts.Node): FnInfo[] {
    const out: FnInfo[] = [];
    const visit = (n: ts.Node) => {
      if (ts.isCallExpression(n)) {
        const fi = this.userFunction(n.expression);
        if (fi) out.push(fi);
      }
      ts.forEachChild(n, visit);
    };
    visit(node);
    return out;
  }

  private userFunction(callee: ts.Expression): FnInfo | undefined {
    if (!ts.isIdentifier(callee)) return undefined;
    const decl = this.symbolOf(callee)?.valueDeclaration;
    return decl ? this.fns.get(decl) : undefined;
  }

  /** If `e` is a call to a tsverify library function, its exported name. */
  private libCall(e: ts.Expression): string | undefined {
    if (!ts.isCallExpression(e) || !ts.isIdentifier(e.expression)) return undefined;
    return this.libImports.get(e.expression.text);
  }

  private contractCount(stmts: readonly ts.Statement[]): number {
    let n = 0;
    while (n < stmts.length) {
      const s = stmts[n]!;
      if (!ts.isExpressionStatement(s)) break;
      const lib = this.libCall(s.expression);
      if (lib !== "requires" && lib !== "ensures" && lib !== "decreases") break;
      n++;
    }
    return n;
  }

  private bodyWithoutContracts(decl: ts.FunctionDeclaration): ts.Statement[] {
    return decl.body!.statements.slice(this.contractCount(decl.body!.statements));
  }

  private topConst(st: ts.VariableStatement): string {
    if (!(st.declarationList.flags & ts.NodeFlags.Const)) {
      throw new Unsupported(st, "only top-level `const` is supported");
    }
    // `const Percent = intRange(0, 100)` and `const Item = record({ ... })`
    // are runtime doors for unverified callers; verified code never calls
    // them, so they have no Dafny counterpart.
    const decls = st.declarationList.declarations;
    if (decls.every((d) => d.initializer && CHECKER_BUILDERS.has(this.libCall(d.initializer) ?? ""))) return "";
    const dummy: FnInfo = { decl: undefined!, name: "", module: this.module, mode: "function", isVoid: false, returnType: undefined, exported: false };
    const c: Ctx = { spec: false, rename: new Map(), allowMethodCall: false, fn: dummy };
    return st.declarationList.declarations
      .map((d) => {
        if (!ts.isIdentifier(d.name) || !d.initializer) throw new Unsupported(d, "unsupported constant");
        const t = d.type ? this.type(d.type) : this.inferredType(d.initializer, d);
        if (!t) throw new Unsupported(d, "top-level constants must be integers or booleans");
        const init = this.coerce(this.expr(d.initializer, c), d.initializer, this.declaredTypeOf(d));
        this.consts.set(d, this.module);
        return this.mark(d, `const ${dafnyName(d.name.text)}: ${t} := ${init}`);
      })
      .join("\n");
  }

  // ---- functions ------------------------------------------------------------

  private functionDecl(fi: FnInfo): string {
    const d = fi.decl;
    this.collectMutableArrays(d.body!);
    this.checkArrayAliases(d.body!);
    const params = d.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.questionToken || p.dotDotDotToken || !p.type) {
        throw new Unsupported(p, "parameters must be plain `name: Type`");
      }
      return `${dafnyName(p.name.text)}: ${this.type(p.type)}`;
    });
    const ret = fi.isVoid ? undefined : this.type(d.type!);
    const base: Ctx = { spec: true, rename: new Map(), allowMethodCall: false, fn: fi };

    const stmts = d.body!.statements;
    const nContracts = this.contractCount(stmts);
    const clauses = this.contractClauses(stmts.slice(0, nContracts), base, fi.exported ? "exported" : "local");

    const body = stmts.slice(nContracts);
    const exec: Ctx = { spec: false, rename: new Map(), allowMethodCall: false, fn: fi };
    if (fi.mode === "function") {
      const header = `function ${fi.name}(${params.join(", ")}): (${RESULT}: ${ret})`;
      return this.mark(d.name!, header) + "\n" + clauses.join("\n") + "\n{\n" + this.fnBody(body, exec, d) + "\n}\n";
    }
    const returns = ret ? ` returns (${RESULT}: ${ret})` : "";
    const header = `method ${fi.name}(${params.join(", ")})${returns}`;
    // Falling off the end of a function returns `undefined`, as in JS.
    const init = this.isOptional(fi.returnType) ? `${RESULT} := TSV_None;\n` : "";
    // Falling off the end of any other function would return `undefined`
    // where the type promises a value: prove it can't happen (TS accepts
    // it after an exhaustive `switch`).
    const end = ret && !init ? this.mark(d.body!, "assert false;") + "\n" : "";
    return this.mark(d.name!, header) + "\n" + clauses.join("\n") + "\n{\n" + init + this.stmts(body, exec) + end + "}\n";
  }

  /** The `requires`, `ensures` and `decreases` a function's body starts with. */
  private contractClauses(stmts: readonly ts.Statement[], base: Ctx, owner: "exported" | "local" | "spec"): string[] {
    const clauses: string[] = [];
    for (const s of stmts) {
      const call = (s as ts.ExpressionStatement).expression as ts.CallExpression;
      const kind = this.libCall(call)!;
      if (kind === "requires") {
        if (owner === "exported") {
          throw new Unsupported(
            s,
            "exported functions are called from unverified code, which tsverify can't hold to `requires`; " +
              "accept every input instead: return `T | undefined` when there is no answer, or narrow the parameter types",
          );
        }
        clauses.push(this.mark(s, `  requires ${this.condition(call, base)}`));
      }
      if (kind === "decreases") {
        if (owner !== "spec") throw new Unsupported(s, "`decreases` on a function is for recursion, which is not in the verified subset; it belongs in loops and spec functions");
        clauses.push(this.mark(s, `  decreases ${call.arguments.map((a) => this.expr(a, base)).join(", ")}`));
      }
      if (kind === "ensures") {
        const arg = this.oneArg(call);
        if (!ts.isArrowFunction(arg) || ts.isBlock(arg.body) || arg.parameters.length > 1) {
          throw new Unsupported(arg, "ensures takes an arrow function: ensures((r: T) => condition)");
        }
        const rename = new Map(base.rename);
        const p = arg.parameters[0];
        if (p) {
          if (!ts.isIdentifier(p.name)) throw new Unsupported(p, "unsupported parameter");
          if (base.fn.isVoid) throw new Unsupported(p, "a void function has no result to name");
          rename.set(p.name.text, RESULT);
        }
        clauses.push(this.mark(s, `  ensures ${this.boolExpr(arg.body, { ...base, rename })}`));
      }
    }
    return clauses;
  }

  private oneArg(call: ts.CallExpression): ts.Expression {
    if (call.arguments.length !== 1) throw new Unsupported(call, "expected exactly one argument");
    return call.arguments[0]!;
  }

  // ---- expression-style function bodies ---------------------------------

  private alwaysExits(stmts: readonly ts.Statement[]): boolean {
    return stmts.some(
      (s) =>
        ts.isReturnStatement(s) ||
        ts.isThrowStatement(s) ||
        (ts.isBlock(s) && this.alwaysExits(s.statements)) ||
        (ts.isIfStatement(s) &&
          !!s.elseStatement &&
          this.alwaysExits(this.asList(s.thenStatement)) &&
          this.alwaysExits(this.asList(s.elseStatement))),
    );
  }

  private asList(s: ts.Statement): readonly ts.Statement[] {
    return ts.isBlock(s) ? s.statements : [s];
  }

  /** const/if/return statements → one Dafny expression. */
  private fnBody(stmts: readonly ts.Statement[], c: Ctx, owner: ts.Node): string {
    const [s, ...rest] = stmts;
    if (!s) {
      if (this.isOptional(c.fn.returnType)) return "TSV_None"; // falls off the end: undefined
      throw new Unsupported(owner, "not all code paths return a value");
    }
    if (ts.isBlock(s)) return this.fnBody([...s.statements, ...rest], c, owner);
    if (ts.isVariableStatement(s)) {
      const lets = s.declarationList.declarations.map((d) => this.mark(d, this.varDecls(d, c)));
      return lets.join("\n") + "\n" + this.fnBody(rest, c, owner);
    }
    if (ts.isExpressionStatement(s)) {
      return this.mark(s, `assert ${this.condition(s.expression as ts.CallExpression, { ...c, spec: true })};`) + "\n" + this.fnBody(rest, c, owner);
    }
    if (ts.isReturnStatement(s)) {
      if (rest.length) throw new Unsupported(rest[0]!, "unreachable code after return");
      if (!s.expression) {
        if (this.isOptional(c.fn.returnType)) return "TSV_None";
        throw new Unsupported(s, "missing return value");
      }
      return this.coerce(this.expr(s.expression, c), s.expression, c.fn.returnType);
    }
    if (ts.isIfStatement(s)) {
      const branch = (b: readonly ts.Statement[]) => this.fnBody(this.alwaysExits(b) ? b : [...b, ...rest], c, owner);
      const thenE = branch(this.asList(s.thenStatement));
      const elseE = branch(s.elseStatement ? this.asList(s.elseStatement) : []);
      return this.mark(s, `if ${this.boolExpr(s.expression, c)} then (\n${thenE}\n) else (\n${elseE}\n)`);
    }
    throw new Unsupported(s, "unsupported statement in a function");
  }

  // ---- method bodies ------------------------------------------------------

  private stmts(list: readonly ts.Statement[], c: Ctx): string {
    return list.map((s) => this.stmt(s, c)).join("");
  }

  private stmt(s: ts.Statement, c: Ctx): string {
    return this.mark(s, this.stmtInner(s, c)) + "\n";
  }

  private stmtInner(s: ts.Statement, c: Ctx): string {
    const call: Ctx = { ...c, allowMethodCall: true };
    if (ts.isVariableStatement(s)) {
      if (!(s.declarationList.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const))) {
        throw new Unsupported(s, "use `let` or `const`, not `var`");
      }
      return s.declarationList.declarations.map((d) => this.mark(d, this.varDecls(d, call))).join("\n");
    }
    if (ts.isExpressionStatement(s)) return this.exprStatement(s.expression, c);
    if (ts.isIfStatement(s)) {
      const els = s.elseStatement ? ` else {\n${this.stmts(this.asList(s.elseStatement), c)}}` : "";
      return `if ${this.boolExpr(s.expression, c)} {\n${this.stmts(this.asList(s.thenStatement), c)}}${els}`;
    }
    if (ts.isWhileStatement(s)) {
      const { clauses, body } = this.loopBody(s.statement, c);
      return `while ${this.boolExpr(s.expression, c)}\n${clauses}{\n${this.stmts(body, c)}}`;
    }
    if (ts.isForStatement(s)) return this.forLoop(s, c);
    if (ts.isForOfStatement(s)) return this.forOfLoop(s, c);
    if (ts.isSwitchStatement(s)) return this.switchStmt(s, c);
    if (ts.isReturnStatement(s)) {
      if (c.fn.isVoid) {
        if (s.expression) throw new Unsupported(s, "a void function cannot return a value");
        return "return;";
      }
      if (!s.expression) {
        if (this.isOptional(c.fn.returnType)) return `${RESULT} := TSV_None;\nreturn;`;
        throw new Unsupported(s, "missing return value");
      }
      return `${RESULT} := ${this.coerce(this.expr(s.expression, call), s.expression, c.fn.returnType)};\nreturn;`;
    }
    if (ts.isThrowStatement(s)) {
      // As in SPARK: a `throw` is allowed only if it is proved unreachable.
      return "assert false;";
    }
    if (ts.isBreakStatement(s)) {
      if (s.label) throw new Unsupported(s, "labelled break is not supported");
      return "break;";
    }
    if (ts.isBlock(s)) return `{\n${this.stmts(s.statements, c)}}`;
    if (ts.isEmptyStatement(s)) return "";
    if (ts.isContinueStatement(s)) throw new Unsupported(s, "`continue` is not supported yet");
    throw new Unsupported(s, `\`${ts.SyntaxKind[s.kind]}\` is not in the verified subset`);
  }

  /** \`var x: T := e;\`, or one such per name of a destructuring pattern. */
  private varDecls(d: ts.VariableDeclaration, c: Ctx): string {
    if (ts.isIdentifier(d.name)) return `var ${this.varDecl(d, c)};`;
    if (!d.initializer) throw new Unsupported(d, "variables must be initialized");
    if (!(ts.getCombinedNodeFlags(d) & ts.NodeFlags.Const)) throw new Unsupported(d.name, "destructuring is only supported with `const`");
    const n = this.tempCounter++;
    const tmp = `d'${n}`;
    const srcT = this.typeOf(d.initializer);
    const out = [`var ${tmp} := ${this.expr(d.initializer, c)};`];
    const bind = (el: ts.BindingElement, value: string) => {
      if (!ts.isIdentifier(el.name)) throw new Unsupported(el.name, "nested destructuring is not supported: destructure in two steps");
      if (el.initializer) throw new Unsupported(el.initializer, "defaults in destructuring are not supported: write `const x = r.x ?? d`");
      const t = this.dafnyTypeOf(this.checker.getTypeAtLocation(el.name), el.name);
      out.push(this.mark(el, `var ${dafnyName(el.name.text)}: ${t} := ${value};`));
    };
    if (ts.isObjectBindingPattern(d.name)) {
      const owner = this.recordOf(srcT) ?? this.variantOf(srcT);
      if (!owner) throw new Unsupported(d.initializer, "object destructuring works on records (and a union variant TypeScript has narrowed to)");
      for (const el of d.name.elements) {
        if (el.dotDotDotToken) throw new Unsupported(el, "`...rest` in object destructuring is not supported: it would need a new record type");
        const key = el.propertyName ?? el.name;
        if (!ts.isIdentifier(key)) throw new Unsupported(key, "destructure fields by name: `const { a, b: renamed } = r`");
        const f = owner.fields.find((x) => x.ts === key.text);
        if (!f) throw new Unsupported(key, `no field \`${key.text}\` here`);
        bind(el, `${tmp}.${f.dafny}`);
      }
      return out.join("\n");
    }
    // Array destructuring: each name is an index read, proved in range like
    // \`xs[i]\` (plain TS gives \`undefined\` typed as T on a short array).
    if (!this.checker.isArrayType(srcT)) throw new Unsupported(d.initializer, "array destructuring works on arrays");
    d.name.elements.forEach((el, i) => {
      if (ts.isOmittedExpression(el)) return;
      if (el.dotDotDotToken) {
        if (!ts.isIdentifier(el.name)) throw new Unsupported(el.name, "write `...rest`");
        out.push(this.mark(el, `var ${dafnyName(el.name.text)}: ${this.dafnyTypeOf(this.checker.getTypeAtLocation(el.name), el.name)} := TSV_ArrSlice(${tmp}, ${i}, |${tmp}|);`));
        return;
      }
      bind(el, `${tmp}[${i}]`);
    });
    return out.join("\n");
  }

  private varDecl(d: ts.VariableDeclaration, c: Ctx): string {
    if (!ts.isIdentifier(d.name)) throw new Unsupported(d, "destructuring is not supported here");
    if (!d.initializer) throw new Unsupported(d, "variables must be initialized");
    const mutable = d.type && this.mutableElement(d.type);
    if (mutable) {
      if (!ts.isArrayLiteralExpression(d.initializer)) {
        throw new Unsupported(d.initializer, "a `T[]` must start as a new array (an array literal), so nothing else can change it");
      }
      this.mutableArrays.add(d);
    }
    const t = mutable ? `JsArray<${this.type(mutable)}>` : d.type ? this.type(d.type) : this.inferredType(d.initializer, d);
    const init = this.coerce(this.expr(d.initializer, c), d.initializer, this.declaredTypeOf(d));
    return `${dafnyName(d.name.text)}${t ? `: ${t}` : ""} := ${init}`;
  }

  /** Unannotated numbers are plain `int`, as in TS (not the initializer's range). */
  private inferredType(init: ts.Expression, at: ts.Node): string {
    const t = this.checker.getTypeAtLocation(init);
    if (this.isOptional(t)) {
      const base = (t as ts.UnionType).types.filter((x) => !(x.flags & ts.TypeFlags.Undefined));
      if (base.every((x) => this.isNumberish(x))) return "TSV_Option<int>";
      if (base.every((x) => this.isBoolish(x))) return "TSV_Option<bool>";
      if (base.every((x) => this.isStringish(x))) return "TSV_Option<JsString>";
    }
    if (this.isNumberish(t)) return "int";
    if (this.isBoolish(t)) return "bool";
    if (this.isStringish(t)) return "JsString";
    if (this.checker.isArrayType(t)) return "";
    if (ts.isObjectLiteralExpression(init)) throw new Unsupported(init, "give the record a type: `const r: R = { ... }`");
    const shape = this.recordShape(t, init);
    if (shape && !shape.endsWith("[]")) {
      const info = this.shapes.get(shape)!;
      const name = this.q(info.module, info.local);
      return this.isOptional(t) ? `TSV_Option<${name}>` : name;
    }
    throw new Unsupported(at, `type \`${this.checker.typeToString(t)}\` is not in the verified subset`);
  }

  /**
   * `a * b` of two variables is nonlinear, which the solver can't bound. When
   * a factor has an `Int<Lo, Hi>` type, a lemma bounds the product between
   * `Lo * b` and `Hi * b`, which are linear. Its `requires` is proved like any
   * other, so the TS type is only a hint.
   */
  private mul(le: ts.Expression, l: string, re: ts.Expression, r: string): string {
    const lr = this.rangeOf(this.typeOf(le));
    const rr = this.rangeOf(this.typeOf(re));
    // A constant factor keeps the product linear: nothing to add.
    if ((lr && lr[0] === lr[1]) || (rr && rr[0] === rr[1])) return `TSV_Mul(${l}, ${r})`;
    // The narrower range gives the tighter linear bounds.
    const useLeft = lr && (!rr || lr[1] - lr[0] <= rr[1] - rr[0]);
    if (useLeft) return `(TSV_MulBetween(${l}, ${r}, ${lr[0]}, ${lr[1]}); TSV_Mul(${l}, ${r}))`;
    if (rr) return `(TSV_MulBetween(${r}, ${l}, ${rr[0]}, ${rr[1]}); TSV_Mul(${l}, ${r}))`;
    return `TSV_Mul(${l}, ${r})`;
  }

  /** The range of an `Int<Lo, Hi>` or a number literal type. */
  private rangeOf(t: ts.Type): [number, number] | undefined {
    if (t.isNumberLiteral()) return [t.value, t.value];
    for (const p of t.getProperties()) {
      if (!String(p.escapedName).startsWith("__@IntBrand")) continue;
      const brand = this.checker.getTypeOfSymbol(p);
      const values = (brand.isUnion() ? brand.types : [brand]).flatMap((x) => (x.isNumberLiteral() ? [x.value] : []));
      if (values.length) return [Math.min(...values), Math.max(...values)];
    }
    return undefined;
  }

  private exprStatement(e: ts.Expression, c: Ctx): string {
    const lib = this.libCall(e);
    if (lib === "assert") {
      return `assert ${this.condition(e as ts.CallExpression, { ...c, spec: true })};`;
    }
    if (lib === "requires" || lib === "ensures") throw new Unsupported(e, `${lib}(...) must come first in the function body`);
    if (lib === "invariant" || lib === "decreases") throw new Unsupported(e, `${lib}(...) must come first in a loop body`);
    if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "push") {
      const arr = this.mutableArray(e.expression.expression);
      if (!arr) throw new Unsupported(e, "`push` works on a local `T[]` (parameters and fields are readonly)");
      if (e.arguments.length === 0 || e.arguments.some((a) => ts.isSpreadElement(a))) {
        throw new Unsupported(e, "`push` takes the new elements (no spreads)");
      }
      const elem = this.elementType(this.typeOf(arr));
      const items = e.arguments.map((a) => this.coerce(this.expr(a, c), a, elem));
      const name = dafnyName(arr.text);
      return `${name} := ${this.mark(e, `TSV_Append(${name}, [${items.join(", ")}])`)};`;
    }
    if (ts.isCallExpression(e)) {
      const fi = this.userFunction(e.expression);
      const call = this.expr(e, { ...c, allowMethodCall: true });
      if (fi?.isVoid) return `${call};`;
      return `var ignored'${this.tempCounter++} := ${call};`;
    }
    if (ts.isBinaryExpression(e)) {
      const ops: Partial<Record<ts.SyntaxKind, string>> = {
        [ts.SyntaxKind.PlusEqualsToken]: "TSV_Add",
        [ts.SyntaxKind.MinusEqualsToken]: "TSV_Sub",
        [ts.SyntaxKind.AsteriskEqualsToken]: "TSV_Mul",
        [ts.SyntaxKind.SlashEqualsToken]: "TSV_Div",
        [ts.SyntaxKind.PercentEqualsToken]: "TSV_Mod",
      };
      if (ts.isElementAccessExpression(e.left)) {
        const arr = this.mutableArray(e.left.expression);
        if (!arr) throw new Unsupported(e.left, "only a local `T[]` can be changed (parameters and fields are readonly)");
        if (e.operatorToken.kind !== ts.SyntaxKind.EqualsToken) throw new Unsupported(e, "only `xs[i] = v` changes an element");
        const name = dafnyName(arr.text);
        const v = this.coerce(this.expr(e.right, c), e.right, this.elementType(this.typeOf(arr)));
        return `${name} := ${this.mark(e, `TSV_Set(${name}, ${this.intExpr(e.left.argumentExpression, c)}, ${v})`)};`;
      }
      const target = this.assignTarget(e.left);
      const declared = this.declaredTypeOfName(e.left);
      if (e.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
        return `${target} := ${this.coerce(this.expr(e.right, { ...c, allowMethodCall: true }), e.right, declared)};`;
      }
      if (this.isOptional(declared)) {
        throw new Unsupported(e, "compound assignment to a `T | undefined` variable: compute into a plain variable first");
      }
      if (this.isStringish(this.typeOf(e.left))) {
        if (e.operatorToken.kind !== ts.SyntaxKind.PlusEqualsToken) throw new Unsupported(e, "only `+=` works on strings");
        return `${target} := ${this.mark(e, `TSV_Concat(${target}, ${this.stringExpr(e.right, c)})`)};`;
      }
      const f = ops[e.operatorToken.kind];
      if (f === "TSV_Mul") return `${target} := ${this.mark(e, this.mul(e.left, target, e.right, this.intExpr(e.right, c)))};`;
      if (f) return `${target} := ${this.mark(e, `${f}(${target}, ${this.expr(e.right, c)})`)};`;
    }
    if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) &&
        (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
      const target = this.assignTarget(e.operand);
      if (this.isOptional(this.declaredTypeOfName(e.operand))) {
        throw new Unsupported(e, "`++`/`--` on a `T | undefined` variable: compute into a plain variable first");
      }
      const f = e.operator === ts.SyntaxKind.PlusPlusToken ? "TSV_Add" : "TSV_Sub";
      return `${target} := ${this.mark(e, `${f}(${target}, 1)`)};`;
    }
    throw new Unsupported(e, "this statement is not in the verified subset");
  }

  /** Registers the function's local `T[]` declarations before its body is translated. */
  private collectMutableArrays(body: ts.Node): void {
    const visit = (n: ts.Node): void => {
      if (ts.isVariableDeclaration(n) && n.type && this.mutableElement(n.type)) this.mutableArrays.add(n);
      ts.forEachChild(n, visit);
    };
    visit(body);
  }

  /** The element type node of `T[]` / `Array<T>`, a local array verified code may change. */
  private mutableElement(t: ts.TypeNode): ts.TypeNode | undefined {
    if (ts.isArrayTypeNode(t)) return t.elementType;
    if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === "Array" && t.typeArguments?.length === 1) {
      return t.typeArguments[0];
    }
    return undefined;
  }

  /** The local mutable array `e` names, if it names one. */
  private mutableArray(e: ts.Expression): ts.Identifier | undefined {
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    if (!ts.isIdentifier(e)) return undefined;
    const decl = this.symbolOf(e)?.valueDeclaration;
    return decl && this.mutableArrays.has(decl) ? e : undefined;
  }

  /**
   * JS arrays are shared by reference, but the model treats them as values:
   * after \`const b = a; b.push(1)\`, \`a\` changed too. So a local \`T[]\` is only
   * read, changed, spread (a copy), passed to a function whose result can't
   * hold an array (it can't hand the array back), or used in a \`return\`, after
   * which nothing changes it.
   */
  private checkArrayAliases(body: ts.Node): void {
    const visit = (n: ts.Node): void => {
      if (ts.isIdentifier(n) && this.mutableArray(n) && !this.arrayUseAllowed(n)) {
        this.problems.push({
          node: n,
          message:
            `\`${n.text}\` is a \`T[]\` that this function changes: other names for it would change too. ` +
            "Read it, spread it (`[...xs]` copies), or return it",
        });
      }
      ts.forEachChild(n, visit);
    };
    visit(body);
  }

  private arrayUseAllowed(id: ts.Identifier): boolean {
    const p = id.parent;
    if (ts.isVariableDeclaration(p) && p.name === id) return true;
    if (ts.isPropertyAccessExpression(p) && p.expression === id) return true; // length, push, slice
    if (ts.isElementAccessExpression(p) && p.expression === id) return true;
    if (ts.isSpreadElement(p)) return true;
    if (ts.isForOfStatement(p) && p.expression === id) return true; // walks its elements (changes to it are rejected there)
    if (ts.isBinaryExpression(p) && p.left === id && p.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      return ts.isArrayLiteralExpression(p.right); // a new array
    }
    if (ts.isCallExpression(p) && p.arguments.includes(id)) {
      if (this.specFunction(p.expression)) return true; // never runs, and returns a number or boolean
      const fi = this.userFunction(p.expression);
      if (fi && !fi.isVoid && fi.returnType && !this.mayHoldArray(fi.returnType)) return true;
    }
    for (let a: ts.Node = id; !ts.isFunctionDeclaration(a); a = a.parent) {
      if (ts.isReturnStatement(a)) return true;
    }
    return false;
  }

  /** Whether a value of type \`t\` could contain an array (directly, or in a record or union). */
  private mayHoldArray(t: ts.Type, seen = new Set<ts.Type>()): boolean {
    if (seen.has(t)) return false;
    seen.add(t);
    if (this.checker.isArrayType(t)) return true;
    if (t.isUnion()) return t.types.some((x) => this.mayHoldArray(x, seen));
    if (this.isNumberish(t) || this.isBoolish(t) || this.isStringish(t) || t.flags & ts.TypeFlags.Undefined) return false;
    return t.getProperties().some((p) => this.mayHoldArray(this.checker.getTypeOfSymbol(p), seen));
  }

  private assignTarget(e: ts.Expression): string {
    if (!ts.isIdentifier(e)) throw new Unsupported(e, "only local variables and elements of a local `T[]` can be assigned");
    return dafnyName(e.text);
  }

  private loopBody(body: ts.Statement, c: Ctx): { clauses: string; body: ts.Statement[] } {
    const stmts = [...this.asList(body)];
    const clauses: string[] = [];
    const spec: Ctx = { ...c, spec: true };
    while (stmts.length) {
      const s = stmts[0]!;
      if (!ts.isExpressionStatement(s)) break;
      const lib = this.libCall(s.expression);
      if (lib !== "invariant" && lib !== "decreases") break;
      const call = s.expression as ts.CallExpression;
      if (lib === "decreases") call.arguments.forEach((a) => this.checkEvaluated(a));
      clauses.push(
        this.mark(
          s,
          lib === "invariant"
            ? `  invariant ${this.condition(call, spec)}`
            : `  decreases ${call.arguments.map((a) => this.expr(a, spec)).join(", ")}`,
        ) + "\n",
      );
      stmts.shift();
    }
    return { clauses: clauses.join(""), body: stmts };
  }

  /**
   * `switch (a.kind)` → an `if` chain of constructor tests. Each `case` must
   * end in `break`, `return` or `throw` (empty cases share the next body), and
   * `default` comes last. A trailing `break` leaves the switch, so it is
   * dropped; any other `break` in a case is rejected, as it would mean
   * something else once the switch is an `if`.
   */
  private switchStmt(s: ts.SwitchStatement, c: Ctx): string {
    const d = s.expression;
    const u = ts.isPropertyAccessExpression(d) ? this.unionOf(this.typeOf(d.expression)) : undefined;
    let test: (lit: ts.Expression) => string | undefined;
    if (u && ts.isPropertyAccessExpression(d) && d.name.text === u.tag) {
      const tagged = ts.factory.createPropertyAccessExpression(d.expression, u.tag);
      test = (lit) => this.tagTest(tagged, lit, c);
    } else if (this.isStringish(this.typeOf(d)) || this.isNumberish(this.typeOf(d))) {
      // `switch` compares with `===`: by value for strings and integers alike.
      const subject = this.expr(d, { ...c, allowMethodCall: false });
      test = (lit) => {
        const isLit = ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit) || ts.isNumericLiteral(lit) ||
          (ts.isPrefixUnaryExpression(lit) && lit.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(lit.operand));
        return isLit ? `(${subject} == ${this.expr(lit, c)})` : undefined;
      };
    } else {
      throw new Unsupported(d, "`switch` is only supported on strings, integers and a tagged union's tag (`switch (a.kind)`)");
    }
    const branches: string[] = [];
    let tests: string[] = [];
    let fallback: string | undefined;
    const clauses = s.caseBlock.clauses;
    clauses.forEach((cl, i) => {
      if (ts.isDefaultClause(cl)) {
        if (i !== clauses.length - 1) throw new Unsupported(cl, "`default` must be the last clause");
        if (tests.length) throw new Unsupported(cl, "a `case` may not fall through into `default`");
      } else {
        const t = test(cl.expression);
        if (!t) throw new Unsupported(cl.expression, "`case` needs a literal");
        tests.push(this.mark(cl.expression, t));
      }
      let body = [...cl.statements];
      if (body.length === 0) {
        if (ts.isDefaultClause(cl)) fallback = "";
        return; // shares the next case's body
      }
      if (body.length === 1 && ts.isBlock(body[0]!)) body = [...body[0].statements];
      const last = body.at(-1);
      if (last && ts.isBreakStatement(last) && !last.label) body.pop();
      else if (!this.alwaysExits(body)) throw new Unsupported(cl, "end each `case` with `break`, `return` or `throw` (no fall-through)");
      this.rejectSwitchBreaks(body);
      const code = this.stmts(body, c);
      if (ts.isDefaultClause(cl)) fallback = code;
      else branches.push(`if ${tests.join(" || ")} {\n${code}}`);
      tests = [];
    });
    if (fallback === undefined) return branches.join(" else ");
    return branches.length ? `${branches.join(" else ")} else {\n${fallback}}` : `{\n${fallback}}`;
  }

  private rejectSwitchBreaks(stmts: readonly ts.Statement[]): void {
    const visit = (n: ts.Node): void => {
      if (ts.isIterationStatement(n, false) || ts.isSwitchStatement(n) || ts.isFunctionLike(n)) return;
      if (ts.isBreakStatement(n)) throw new Unsupported(n, "`break` inside a `case` is only supported as its last statement");
      ts.forEachChild(n, visit);
    };
    stmts.forEach(visit);
  }

  /** `for (init; cond; incr) body` → `{ init; while cond { body; incr } }`. */
  private forLoop(s: ts.ForStatement, c: Ctx): string {
    let init = "";
    if (s.initializer) {
      if (!ts.isVariableDeclarationList(s.initializer) || !(s.initializer.flags & ts.NodeFlags.Let)) {
        throw new Unsupported(s.initializer, "for-loop initializer must be `let i = ...`");
      }
      init = s.initializer.declarations.map((d) => this.mark(d, `var ${this.varDecl(d, c)};`)).join("\n") + "\n";
    }
    if (!s.condition) throw new Unsupported(s, "for-loop needs a condition");
    const incr = s.incrementor ? this.mark(s.incrementor, this.exprStatement(s.incrementor, c)) + "\n" : "";
    const { clauses, body } = this.loopBody(s.statement, c);
    return `{\n${init}while ${this.boolExpr(s.condition, c)}\n${clauses}{\n${this.stmts(body, c)}${incr}}\n}`;
  }

  /**
   * \`for (const x of xs)\` and \`for (const [i, x] of xs.entries())\` over an
   * array: an index loop. In the body's \`invariant\`s, \`i\` is the count of
   * elements done so far, which also holds once the loop ends; \`x\` may not
   * appear there, as there is no element after the last.
   */
  private forOfLoop(s: ts.ForOfStatement, c: Ctx): string {
    if (s.awaitModifier) throw new Unsupported(s, "`for await` is not supported");
    const list = s.initializer;
    if (!ts.isVariableDeclarationList(list) || !(list.flags & ts.NodeFlags.Const) || list.declarations.length !== 1) {
      throw new Unsupported(list, "write `for (const x of xs)`");
    }
    const binding = list.declarations[0]!.name;
    let arr: ts.Expression = s.expression;
    let indexName: ts.Identifier | undefined;
    let elemName: ts.Identifier | undefined;
    if (ts.isIdentifier(binding)) {
      elemName = binding;
    } else if (
      ts.isArrayBindingPattern(binding) &&
      ts.isCallExpression(arr) && ts.isPropertyAccessExpression(arr.expression) && arr.expression.name.text === "entries" && arr.arguments.length === 0
    ) {
      const [ib, xb, ...more] = binding.elements;
      const plain = (b: ts.ArrayBindingElement | undefined) =>
        b && ts.isBindingElement(b) && ts.isIdentifier(b.name) && !b.initializer && !b.dotDotDotToken ? b.name : undefined;
      indexName = plain(ib);
      elemName = plain(xb);
      if (!indexName || more.length || (xb && !elemName)) throw new Unsupported(binding, "write `for (const [i, x] of xs.entries())`");
      arr = arr.expression.expression;
    } else {
      throw new Unsupported(binding, "write `for (const x of xs)`, or `for (const [i, x] of xs.entries())` for the index");
    }
    const arrT = this.typeOf(arr);
    if (this.isStringish(arrT)) {
      throw new Unsupported(
        s.expression,
        "`for…of` on a string walks code points (an emoji is one step) while `length` and `s[i]` count code units (an emoji is two); loop over `s[i]` with an index",
      );
    }
    if (!this.checker.isArrayType(arrT)) throw new Unsupported(s.expression, "`for…of` is only supported on arrays");
    // JS walks the live array: pushing to it inside the loop would make it longer, maybe forever.
    if (ts.isIdentifier(arr) && this.mutableArray(arr)) {
      const name = arr.text;
      const changes = (n: ts.Node): boolean => {
        if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ts.isIdentifier(n.expression.expression) && n.expression.expression.text === name) return true;
        if (ts.isBinaryExpression(n) && n.operatorToken.kind >= ts.SyntaxKind.FirstAssignment && n.operatorToken.kind <= ts.SyntaxKind.LastAssignment) {
          let t = n.left;
          while (ts.isElementAccessExpression(t)) t = t.expression;
          if (ts.isIdentifier(t) && t.text === name) return true;
        }
        return !!ts.forEachChild(n, changes);
      };
      if (changes(s.statement)) {
        throw new Unsupported(arr, `the loop changes \`${name}\` while walking it: JS's \`for…of\` sees the change (a \`push\` makes it walk on, maybe forever); walk a copy, \`[...${name}]\`, or use an index loop`);
      }
    }
    const n = this.tempCounter++;
    const a = `a'${n}`;
    const i = `i'${n}`;
    const elemT = this.elementType(arrT)!;
    const { clauses, body } = this.loopBody(s.statement, this.withLoopNames(c, indexName, elemName, i));
    const binds =
      (indexName ? `var ${dafnyName(indexName.text)}: int := ${i};\n` : "") +
      (elemName ? `var ${dafnyName(elemName.text)}: ${this.dafnyTypeOf(elemT, elemName)} := ${a}[${i}];\n` : "");
    return (
      `{\nvar ${a}: ${this.dafnyTypeOf(arrT, arr)} := ${this.expr(arr, c)};\nvar ${i}: int := 0;\n` +
      `while ${i} < |${a}|\n  invariant 0 <= ${i} <= |${a}|\n${clauses}  decreases |${a}| - ${i}\n{\n${binds}${this.stmts(body, c)}${i} := ${i} + 1;\n}\n}`
    );
  }

  /** The context for a \`for…of\` loop's invariants: the index is the loop counter; the element isn't there. */
  private withLoopNames(c: Ctx, index: ts.Identifier | undefined, elem: ts.Identifier | undefined, counter: string): Ctx {
    const rename = new Map(c.rename);
    if (index) rename.set(index.text, counter);
    if (elem) rename.set(elem.text, ELEMENT_IN_INVARIANT);
    return { ...c, rename };
  }

  // ---- expressions --------------------------------------------------------

  private isNumberish(t: ts.Type): boolean {
    if (t.flags & ts.TypeFlags.NumberLike) return true;
    if (t.isIntersection()) return t.types.some((x) => this.isNumberish(x));
    if (t.isUnion()) return t.types.every((x) => this.isNumberish(x));
    return false;
  }

  private isStringish(t: ts.Type): boolean {
    if (t.flags & ts.TypeFlags.StringLike) return true;
    if (t.isUnion()) return t.types.every((x) => this.isStringish(x));
    return false;
  }

  /** A string's UTF-16 code units, as a Dafny sequence. */
  private stringLiteral(text: string): string {
    return `[${Array.from({ length: text.length }, (_, i) => text.charCodeAt(i)).join(", ")}]`;
  }

  private stringExpr(e: ts.Expression, c: Ctx): string {
    if (!this.isStringish(this.typeOf(e))) throw new Unsupported(e, "expected a string");
    return this.expr(e, c);
  }

  private isBoolish(t: ts.Type): boolean {
    if (t.flags & ts.TypeFlags.BooleanLike) return true;
    if (t.isUnion()) return t.types.every((x) => this.isBoolish(x));
    return false;
  }

  private typeOf(e: ts.Expression): ts.Type {
    return this.chainTypes.get(e) ?? this.checker.getTypeAtLocation(e);
  }

  // ---- optional chains: \`a?.b.c\` ------------------------------------------

  /** Inside an optional chain: the receiver, unwrapped, as Dafny. */
  private chainSubst = new Map<ts.Node, string>();
  /** Inside an optional chain: types without the chain's \`undefined\`. */
  private chainTypes = new Map<ts.Node, ts.Type>();
  /** \`?.\` tokens being translated as their chain, so not rejected. */
  private chainOk = new Set<ts.Node>();
  /** Chain ends being translated, so not entered again. */
  private chainEnds = new Set<ts.Node>();

  /**
   * \`a?.b.c\`: if \`a\` is \`undefined\`, the whole chain is, as in JS; otherwise
   * it is \`a.b.c\` (made optional unless it already is). With several \`?.\`,
   * the receiver is itself a chain, translated the same way.
   */
  private optionalChain(e: ts.Expression, c: Ctx): string {
    // The last \`?.\` before e: what is left of the chain hangs on its receiver.
    const between: ts.Expression[] = [];
    let k: ts.Expression = e;
    const qd = (n: ts.Node) =>
      (ts.isPropertyAccessExpression(n) || ts.isElementAccessExpression(n) || ts.isCallExpression(n)) && !!n.questionDotToken;
    while (!qd(k)) {
      if (!(ts.isPropertyAccessExpression(k) || ts.isElementAccessExpression(k) || ts.isCallExpression(k) || ts.isNonNullExpression(k))) {
        throw new Unsupported(e, "unexpected optional chain");
      }
      k = k.expression;
      between.push(k);
    }
    if (ts.isCallExpression(k)) throw new Unsupported(k, "`f?.()` is not supported: functions can't be passed around in verified code");
    const recv = (k as ts.PropertyAccessExpression | ts.ElementAccessExpression).expression;
    const n = this.tempCounter++;
    const o = `o'${n}`;
    const recvType = this.typeOf(recv);
    const option = this.asOption(recv, { ...c, allowMethodCall: false });
    // The value the chain would have on a present receiver: optional only if its own type is.
    const ownType = (x: ts.Expression): ts.Type => {
      if (ts.isPropertyAccessExpression(x)) {
        const sym = this.checker.getSymbolAtLocation(x.name);
        if (sym) return this.checker.getTypeOfSymbol(sym);
      }
      // In a chain, a call's signature has the chain's \`undefined\` added and the
      // API can't tell it apart. Of the methods allowed here only \`find\` returns
      // \`T | undefined\` itself; for it, the chain and the method both give \`undefined\`.
      if (ts.isCallExpression(x)) {
        const t = this.typeOf(x);
        const m = ts.isPropertyAccessExpression(x.expression) ? x.expression.name.text : "";
        return m === "find" ? t : this.checker.getNonNullableType(t);
      }
      return this.checker.getNonNullableType(this.typeOf(x));
    };
    const saved = { subst: new Map(this.chainSubst), types: new Map(this.chainTypes) };
    this.chainSubst.set(recv, `${o}.TSV_value`);
    this.chainTypes.set(recv, this.checker.getNonNullableType(recvType));
    for (const x of between) if (x !== recv) this.chainTypes.set(x, this.checker.getNonNullableType(this.typeOf(x)));
    const own = ownType(e);
    this.chainTypes.set(e, own);
    this.chainOk.add(k);
    this.chainEnds.add(e);
    let rest: string;
    try {
      rest = this.expr(e, c);
    } finally {
      this.chainSubst = saved.subst;
      this.chainTypes = saved.types;
      this.chainOk.delete(k);
      this.chainEnds.delete(e);
    }
    const value = this.isOptional(own)
      ? rest
      : `TSV_Option<${this.dafnyTypeOf(own, e)}>.TSV_Some(${rest})`; // typed: Dafny would infer a string or array as a seq
    return `(var ${o} := ${option}; if ${o}.TSV_Some? then ${value} else TSV_None)`;
  }

  // ---- `T | undefined` ------------------------------------------------------

  private isOptional(t: ts.Type | undefined): boolean {
    return !!t && t.isUnion() && t.types.some((x) => (x.flags & ts.TypeFlags.Undefined) !== 0);
  }

  /** The global `undefined`, not a variable that happens to be called that. */
  private isUndefinedLiteral(e: ts.Expression): boolean {
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    if (!ts.isIdentifier(e) || e.text !== "undefined") return false;
    const decl = this.checker.getSymbolAtLocation(e)?.valueDeclaration;
    return !decl || decl.getSourceFile() !== this.sf;
  }

  /** Declared (not narrowed) type of a variable, parameter or ensures result. */
  private declaredTypeOfName(e: ts.Expression): ts.Type | undefined {
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    const field = this.recordField(e);
    if (field) {
      const sym = this.checker.getSymbolAtLocation(field.name);
      return sym ? this.checker.getTypeOfSymbol(sym) : undefined;
    }
    if (!ts.isIdentifier(e) || this.isUndefinedLiteral(e)) return undefined;
    const sym = this.symbolOf(e);
    return sym ? this.checker.getTypeOfSymbol(sym) : undefined;
  }

  private declaredTypeOf(d: ts.VariableDeclaration): ts.Type | undefined {
    return d.type ? this.checker.getTypeFromTypeNode(d.type) : undefined;
  }

  /** `r.f` on one of this file's records. */
  private recordField(e: ts.Expression): ts.PropertyAccessExpression | undefined {
    if (!ts.isPropertyAccessExpression(e) || this.checker.isArrayType(this.typeOf(e.expression))) return undefined;
    const t = this.typeOf(e.expression);
    if (this.recordOf(t)) return e;
    const v = this.variantOf(t);
    return v && e.name.text !== v.union.tag ? e : undefined;
  }

  /** `r.f` as Dafny, without unwrapping a \`T | undefined\` field. */
  private rawField(e: ts.PropertyAccessExpression, c: Ctx): string {
    const t = this.typeOf(e.expression);
    const owner = this.recordOf(t) ?? this.variantOf(t)!;
    const f = owner.fields.find((x) => x.ts === e.name.text);
    if (!f) throw new Unsupported(e.name, `no field \`${e.name.text}\` here`);
    return `(${this.expr(e.expression, { ...c, allowMethodCall: false })}).${f.dafny}`;
  }

  /** Wraps a plain value going into a `T | undefined` slot: v becomes TSV_Some(v). */
  private coerce(d: string, src: ts.Expression, target: ts.Type | undefined): string {
    if (!target) return d;
    const s = this.typeOf(src);
    const want = this.recordShape(target, src);
    // Literals take their type from the slot; their parts are checked one by one.
    const literal = this.isUndefinedLiteral(src) || ts.isObjectLiteralExpression(src) || ts.isArrayLiteralExpression(src);
    const got = literal ? want : this.recordShape(s, src);
    if (want !== got) {
      throw new Unsupported(src, `a \`${this.showShape(got) || this.checker.typeToString(s)}\` can't be used as a \`${this.showShape(want) || this.checker.typeToString(target)}\`: build a new value of that type`);
    }
    const elem = (t: ts.Type) =>
      this.checker.isArrayType(t) ? this.checker.getTypeArguments(t as ts.TypeReference)[0] : undefined;
    const te = elem(target);
    const se = elem(s);
    if (te && se && !ts.isArrayLiteralExpression(src) && this.isOptional(te) !== this.isOptional(se)) {
      throw new Unsupported(src, "an array of `T` can't be used as an array of `T | undefined` (or back); build it element by element");
    }
    if (this.isOptional(target) && !this.isOptional(s) && !(s.flags & ts.TypeFlags.Undefined)) {
      // Dafny may infer a string as its base type, seq<TSV_Unit>, and TSV_Option
      // is non-variant: name the type so the value is checked as a JsString.
      return this.isStringish(s) ? `TSV_Option<JsString>.TSV_Some(${d})` : `TSV_Some(${d})`;
    }
    return d;
  }

  /** `e` as a TSV_Option value, whatever TS narrowed it to. */
  private asOption(e: ts.Expression, c: Ctx): string {
    while (ts.isParenthesizedExpression(e)) e = e.expression;
    if (this.isUndefinedLiteral(e)) return "TSV_None";
    if (ts.isIdentifier(e) && this.isOptional(this.declaredTypeOfName(e))) return this.mark(e, this.rawIdentifier(e, c));
    const field = this.recordField(e);
    if (field && this.isOptional(this.declaredTypeOfName(e))) return this.mark(e, this.rawField(field, c));
    const t = this.typeOf(e);
    if (this.isOptional(t) || t.flags & ts.TypeFlags.Undefined) return this.expr(e, c);
    return `TSV_Some(${this.expr(e, c)})`;
  }

  private boolExpr(e: ts.Expression, c: Ctx): string {
    if (!this.isBoolish(this.typeOf(e))) {
      throw new Unsupported(e, "condition must be a boolean (no truthiness: write an explicit comparison)");
    }
    return this.expr(e, c);
  }

  private intExpr(e: ts.Expression, c: Ctx): string {
    const t = this.typeOf(e);
    if (!this.isNumberish(t)) {
      if (this.isOptional(t) && (t as ts.UnionType).types.every((x) => x.flags & ts.TypeFlags.Undefined || this.isNumberish(x))) {
        throw new Unsupported(e, "this may be `undefined`, where an integer is needed: check for `undefined` first");
      }
      throw new Unsupported(e, "expected an integer");
    }
    return this.expr(e, c);
  }

  private expr(e: ts.Expression, c: Ctx): string {
    return this.mark(e, this.exprInner(e, c));
  }

  private exprInner(e: ts.Expression, c: Ctx): string {
    const inner: Ctx = { ...c, allowMethodCall: false };
    const sub = this.chainSubst.get(e);
    if (sub !== undefined) return sub;
    if (ts.isOptionalChain(e) && !this.chainEnds.has(e) && !this.chainTypes.has(e)) return this.optionalChain(e, c);
    if (ts.isParenthesizedExpression(e)) return `(${this.expr(e.expression, c)})`;
    if (ts.isNumericLiteral(e)) {
      const v = Number(e.text);
      if (!Number.isSafeInteger(v)) throw new Unsupported(e, "only safe integer literals are supported");
      return String(v);
    }
    if (ts.isStringLiteral(e) || ts.isNoSubstitutionTemplateLiteral(e)) return this.stringLiteral(e.text);
    if (ts.isTemplateExpression(e)) return this.template(e, c);
    if (ts.isTaggedTemplateExpression(e)) throw new Unsupported(e, "tagged templates are not supported");
    if (e.kind === ts.SyntaxKind.TrueKeyword) return "true";
    if (e.kind === ts.SyntaxKind.FalseKeyword) return "false";
    if (ts.isIdentifier(e)) return this.identifier(e, c);
    if (ts.isPrefixUnaryExpression(e)) {
      if (e.operator === ts.SyntaxKind.MinusToken) {
        const x = this.intExpr(e.operand, inner);
        // As for `+` in contracts: `-xs[0]` would have to be in the element type's range.
        return ts.isNumericLiteral(e.operand) ? `(-${x})` : `(-(${x} as int))`;
      }
      if (e.operator === ts.SyntaxKind.ExclamationToken) return `!${this.boolExpr(e.operand, inner)}`;
      throw new Unsupported(e, "`++`/`--` are only allowed as statements");
    }
    if (ts.isBinaryExpression(e)) return this.binary(e, inner);
    if (ts.isConditionalExpression(e)) {
      const t = this.typeOf(e);
      const yes = this.coerce(this.expr(e.whenTrue, inner), e.whenTrue, t);
      const no = this.coerce(this.expr(e.whenFalse, inner), e.whenFalse, t);
      return `(if ${this.boolExpr(e.condition, inner)} then ${yes} else ${no})`;
    }
    if (ts.isPropertyAccessExpression(e)) {
      if (e.questionDotToken && !this.chainOk.has(e)) throw new Unsupported(e, "`?.` is not supported here: check for `undefined` first");
      if (e.name.text === "length" && (this.checker.isArrayType(this.typeOf(e.expression)) || this.isStringish(this.typeOf(e.expression)))) {
        return `|${this.expr(e.expression, inner)}|`;
      }
      if (this.recordField(e)) {
        // Narrowed by TS (`if (r.f !== undefined)`): read the value, as for variables.
        const t = this.typeOf(e);
        const raw = this.rawField(e, inner);
        if (this.isOptional(this.declaredTypeOfName(e)) && !this.isOptional(t) && !(t.flags & ts.TypeFlags.Undefined)) {
          return `${raw}.TSV_value`;
        }
        return raw;
      }
      const u = this.unionOf(this.typeOf(e.expression));
      if (u && e.name.text === u.tag) {
        throw new Unsupported(e, `the tag \`${u.tag}\` can only be compared with a string (\`===\`, \`!==\`) or switched on`);
      }
      if (u) {
        throw new Unsupported(e, `\`${e.name.text}\` is not on every variant of \`${u.tsName}\`: check \`.${u.tag}\` first`);
      }
      throw new Unsupported(e, `\`${e.getText(this.sf)}\` is not in the verified subset`);
    }
    if (ts.isElementAccessExpression(e)) {
      if (this.isStringish(this.typeOf(e.expression))) {
        let outer: ts.Node = e;
        while (ts.isParenthesizedExpression(outer.parent)) outer = outer.parent;
        const p = outer.parent;
        const K = ts.SyntaxKind;
        // Compared (\`===\`, \`!==\`, \`switch\`): half a character is harmless, as no new string is made.
        const compared =
          (ts.isBinaryExpression(p) && (p.operatorToken.kind === K.EqualsEqualsEqualsToken || p.operatorToken.kind === K.ExclamationEqualsEqualsToken)) ||
          (ts.isSwitchStatement(p) && p.expression === outer);
        const f = compared ? "TSV_UnitAt" : "TSV_At";
        return `${f}(${this.expr(e.expression, inner)}, ${this.intExpr(e.argumentExpression, inner)})`;
      }
      if (!this.checker.isArrayType(this.typeOf(e.expression))) {
        throw new Unsupported(e, "indexing is only supported on arrays");
      }
      return `(${this.expr(e.expression, inner)})[${this.intExpr(e.argumentExpression, inner)}]`;
    }
    if (ts.isAsExpression(e)) {
      if (ts.isTypeReferenceNode(e.type) && e.type.typeName.getText(this.sf) === "const") {
        throw new Unsupported(e, "`as const` is not supported");
      }
      const t = this.type(e.type);
      const target = this.checker.getTypeFromTypeNode(e.type);
      if (target.isUnion() && target.types.every((x) => x.isStringLiteral())) {
        // \`s as Unit\`: proved to be one of the union's strings.
        const n = this.tempCounter++;
        return this.mark(e, `(var c'${n}: ${t} := ${this.stringExpr(e.expression, inner)}; c'${n})`);
      }
      if (!t.startsWith("Int_") && !t.startsWith("Ints_") && !this.aliases.has(e.type.getText(this.sf))) {
        throw new Unsupported(e, "`as` is only allowed to Int types and string-literal unions (the verifier proves the value fits)");
      }
      return `(${this.intExpr(e.expression, inner)} as ${t})`;
    }
    if (ts.isCallExpression(e)) return this.call(e, c);
    if (ts.isArrayLiteralExpression(e)) {
      // A JS array literal without holes is exactly a sequence; `...xs`
      // copies the elements of an array.
      let arr = this.checker.getContextualType(e) ?? this.typeOf(e);
      // In a `T[] | undefined` slot the literal itself is the `T[]`.
      if (arr.isUnion()) arr = arr.types.find((t) => this.checker.isArrayType(t)) ?? arr;
      const elem = this.elementType(arr);
      const pieces: string[] = [];
      let run: string[] = [];
      for (const el of e.elements) {
        if (ts.isOmittedExpression(el)) throw new Unsupported(el, "array literals may not have holes");
        if (ts.isSpreadElement(el)) {
          if (!this.checker.isArrayType(this.typeOf(el.expression))) throw new Unsupported(el, "only arrays can be spread here");
          if (run.length) pieces.push(`[${run.join(", ")}]`);
          run = [];
          pieces.push(this.coerce(this.expr(el.expression, inner), el.expression, arr));
        } else {
          run.push(this.coerce(this.expr(el, inner), el, elem));
        }
      }
      if (run.length || pieces.length === 0) pieces.push(`[${run.join(", ")}]`);
      if (c.spec) return `(${pieces.join(" + ")})`;
      return pieces.reduce((acc, x) => `TSV_Append(${acc}, ${x})`);
    }
    if (ts.isObjectLiteralExpression(e)) return this.recordLiteral(e, inner);
    if (ts.isNonNullExpression(e)) throw new Unsupported(e, "`!` non-null assertions are not allowed");
    throw new Unsupported(e, `\`${ts.SyntaxKind[e.kind]}\` is not in the verified subset`);
  }

  /**
   * `{ a: x, b }` builds a record; `{ ...r, b: y }` copies `r` with `b`
   * replaced, which is Dafny's `r.(b := y)`. The record type comes from
   * context (an annotation, a parameter or a return type).
   */
  private recordLiteral(e: ts.ObjectLiteralExpression, c: Ctx): string {
    const ctx = this.checker.getContextualType(e);
    const shape = ctx ? this.recordShape(ctx, e) : "";
    if (!shape || shape.endsWith("[]")) throw new Unsupported(e, "give the record a type: `const r: R = { ... }`");
    const target = this.shapes.get(shape)!;
    if ("variants" in target) return this.variantLiteral(e, target, c);
    const rec = target;
    let base: string | undefined;
    const set = new Map<string, string>();
    e.properties.forEach((p, i) => {
      if (ts.isSpreadAssignment(p)) {
        if (i !== 0) throw new Unsupported(p, "a spread must come first: `{ ...r, field: value }`");
        const got = this.recordShape(this.typeOf(p.expression), p.expression);
        if (got !== rec.name || this.isOptional(this.typeOf(p.expression))) {
          throw new Unsupported(p.expression, `only a \`${rec.tsName}\` can be spread into a \`${rec.tsName}\``);
        }
        base = this.expr(p.expression, c);
        return;
      }
      if (!(ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) || !ts.isIdentifier(p.name)) {
        throw new Unsupported(p, "record literals may only have `name: value`, `name` and a leading `...r`");
      }
      const f = rec.fields.find((x) => x.ts === (p.name as ts.Identifier).text);
      if (!f) throw new Unsupported(p, `\`${rec.tsName}\` has no field \`${p.name.text}\``);
      if (set.has(f.dafny)) throw new Unsupported(p, `field \`${f.ts}\` is set twice`);
      const v = ts.isPropertyAssignment(p) ? p.initializer : p.name;
      set.set(f.dafny, this.mark(p, this.coerce(this.expr(v, c), v, f.type)));
    });
    if (base !== undefined) {
      if (set.size === 0) return base;
      return `(${base}).(${[...set].map(([k, v]) => `${k} := ${v}`).join(", ")})`;
    }
    const missing = rec.fields.filter((f) => !set.has(f.dafny));
    if (missing.length) throw new Unsupported(e, `missing field \`${missing[0]!.ts}\``);
    return `${this.q(rec.module, rec.ctor)}(${rec.fields.map((f) => set.get(f.dafny)).join(", ")})`;
  }

  /**
   * `a${x}b` → concatenations. Pieces may be strings, Ints (decimal, as JS
   * writes every safe integer) and booleans; anything else, `undefined` in
   * particular, would print something the type doesn't say.
   */
  private template(e: ts.TemplateExpression, c: Ctx): string {
    const pieces: string[] = [];
    if (e.head.text) pieces.push(this.stringLiteral(e.head.text));
    for (const span of e.templateSpans) {
      const x = span.expression;
      const t = this.typeOf(x);
      if (this.isStringish(t)) pieces.push(this.expr(x, c));
      else if (this.isNumberish(t)) pieces.push(this.mark(x, `TSV_IntStr(${this.expr(x, c)})`));
      else if (this.isBoolish(t)) pieces.push(`TSV_BoolStr(${this.expr(x, c)})`);
      else throw new Unsupported(x, "only strings, integers and booleans can go in a template literal");
      if (span.literal.text) pieces.push(this.stringLiteral(span.literal.text));
    }
    if (pieces.length === 0) return "[]";
    if (c.spec) return `(${pieces.join(" + ")})`;
    return pieces.reduce((acc, p) => `TSV_Concat(${acc}, ${p})`);
  }

  /** `{ kind: "add", item }` picks the variant by its tag; `{ ...a, item }` copies a narrowed one. */
  private variantLiteral(e: ts.ObjectLiteralExpression, u: UnionInfo, c: Ctx): string {
    let v: VariantInfo | undefined;
    let base: string | undefined;
    const rest: (ts.PropertyAssignment | ts.ShorthandPropertyAssignment)[] = [];
    e.properties.forEach((p, i) => {
      if (ts.isSpreadAssignment(p)) {
        if (i !== 0) throw new Unsupported(p, "a spread must come first: `{ ...r, field: value }`");
        const sv = this.variantOf(this.typeOf(p.expression));
        if (!sv || sv.union !== u) {
          throw new Unsupported(p.expression, `only a \`${u.tsName}\` known to be one variant can be spread here: check \`.${u.tag}\` first`);
        }
        v = sv;
        base = this.expr(p.expression, c);
        return;
      }
      if (!(ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) || !ts.isIdentifier(p.name)) {
        throw new Unsupported(p, "record literals may only have `name: value`, `name` and a leading `...r`");
      }
      if (p.name.text !== u.tag) return void rest.push(p);
      if (base !== undefined) throw new Unsupported(p, `a copy keeps its variant: build a new \`${u.tsName}\` to change \`${u.tag}\``);
      const lit = ts.isPropertyAssignment(p) ? p.initializer : undefined;
      if (!lit || !(ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit))) {
        throw new Unsupported(p, `\`${u.tag}\` must be a string literal`);
      }
      v = u.variants.find((x) => x.tag === lit.text);
      if (!v) throw new Unsupported(lit, `no variant of \`${u.tsName}\` has ${u.tag} "${lit.text}"`);
    });
    if (!v) throw new Unsupported(e, `missing \`${u.tag}\``);
    const variant = v;
    const set = new Map<string, string>();
    for (const p of rest) {
      const name = (p.name as ts.Identifier).text;
      const f = variant.fields.find((x) => x.ts === name);
      if (!f) throw new Unsupported(p, `the "${variant.tag}" variant of \`${u.tsName}\` has no field \`${name}\``);
      if (set.has(f.dafny)) throw new Unsupported(p, `field \`${f.ts}\` is set twice`);
      const val = ts.isPropertyAssignment(p) ? p.initializer : p.name;
      set.set(f.dafny, this.mark(p, this.coerce(this.expr(val, c), val, f.type)));
    }
    if (base !== undefined) {
      if (set.size === 0) return base;
      return `(${base}).(${[...set].map(([k, x]) => `${k} := ${x}`).join(", ")})`;
    }
    const missing = variant.fields.filter((f) => !set.has(f.dafny));
    if (missing.length) throw new Unsupported(e, `missing field \`${missing[0]!.ts}\``);
    const ctor = this.q(u.module, variant.ctor);
    if (variant.fields.length === 0) return ctor;
    return `${ctor}(${variant.fields.map((f) => set.get(f.dafny)).join(", ")})`;
  }

  /** `a.kind === "add"` as a Dafny constructor test, if that is what `acc === lit` is. */
  private tagTest(acc: ts.Expression, lit: ts.Expression, c: Ctx): string | undefined {
    if (!ts.isPropertyAccessExpression(acc) || !(ts.isStringLiteral(lit) || ts.isNoSubstitutionTemplateLiteral(lit))) return undefined;
    const u = this.unionOf(this.typeOf(acc.expression));
    if (!u || acc.name.text !== u.tag) return undefined;
    if (acc.questionDotToken) throw new Unsupported(acc, "`?.` is not supported: check for `undefined` first");
    const v = u.variants.find((x) => x.tag === lit.text);
    if (!v) throw new Unsupported(lit, `no variant of \`${u.tsName}\` has ${u.tag} "${lit.text}"`);
    return `(${this.expr(acc.expression, c)}).${v.ctor}?`;
  }

  /** \`xs.map(...)\`, \`xs.includes(v)\` and the other array methods in the subset. */
  /**
   * An array method call, \`xs.name(...args)\`, or tsverify's \`findIndex(xs, ...args)\`
   * (\`lib\`): \`arr\` is the array, \`xs\` its translation.
   */
  private arrayMethod(
    e: ts.CallExpression,
    name: string,
    nameNode: ts.Node,
    arr: ts.Expression,
    args: readonly ts.Expression[],
    xs: string,
    c: Ctx,
    lib = false,
  ): string {
    const arrT = this.typeOf(arr);
    const elemT = this.elementType(arrT)!;
    if (!lib && ["findIndex", "findLastIndex", "indexOf", "lastIndexOf"].includes(name)) {
      throw new Unsupported(
        nameNode,
        `\`${name}\` returns -1 when nothing matches, a number that is easy to misuse (\`xs.at(-1)\` and \`slice(-1)\` read from the end); ` +
          (name === "findIndex" || name === "indexOf" || name === "lastIndexOf"
            ? `use \`${name}(xs, ...)\` from "tsverify", which returns \`Nat | undefined\`, or \`find\` or \`includes\``
            : "use `findIndex(xs, ...)` from \"tsverify\", which returns `Nat | undefined`, or `find`, or a loop"),
      );
    }
    if (name === "includes") {
      const v = args[0];
      if (!v || args.length !== 1 || ts.isSpreadElement(v)) throw new Unsupported(e, "`includes` takes the value to look for");
      const parts = elemT.isUnion() ? elemT.types.filter((t) => !(t.flags & ts.TypeFlags.Undefined)) : [elemT];
      if (!parts.every((t) => this.isNumberish(t) || this.isBoolish(t) || this.isStringish(t))) {
        throw new Unsupported(e, "`includes` compares records and arrays by reference; it only works on arrays of integers, strings or booleans");
      }
      return `(${this.coerce(this.expr(v, c), v, elemT)} in ${xs})`;
    }
    if (name === "sort") {
      throw new Unsupported(
        nameNode,
        "`sort` changes the array in place, which every other reference to it sees; use `xs.toSorted((a, b) => ...)`, which returns a sorted copy",
      );
    }
    if (name === "toSorted" && args.length === 0) {
      throw new Unsupported(
        e,
        "`toSorted()` without a comparator compares elements as strings (`[10, 9, 1]` gives `[1, 10, 9]`); pass one: `xs.toSorted((a, b) => a - b)`",
      );
    }
    if (name === "join" && !lib) {
      if (args.length > 1) throw new Unsupported(e, "`join` takes an optional separator");
      // JS writes \`undefined\` as "" and a record as "[object Object]": only
      // elements whose text is their value are joined.
      let piece: (x: string) => string;
      if (this.isStringish(elemT)) piece = (x) => x;
      else if (this.isNumberish(elemT)) piece = (x) => `TSV_IntStr(${x})`;
      else if (this.isBoolish(elemT)) piece = (x) => `TSV_BoolStr(${x})`;
      else {
        throw new Unsupported(
          e,
          "`join` works on arrays of strings, integers or booleans: JS writes `undefined` as \"\" and a record as \"[object Object]\"; `map` the elements to strings first",
        );
      }
      const sep = args[0] ? this.stringExpr(args[0], c) : "[44]"; // JS joins with "," by default
      const n = this.tempCounter++;
      const strs = this.isStringish(elemT) ? xs : `(var a'${n} := ${xs}; seq(|a'${n}|, i'${n} requires 0 <= i'${n} < |a'${n}| => ${piece(`a'${n}[i'${n}]`)}))`;
      return this.mark(e, `TSV_Join(${strs}, ${sep})`);
    }
    const roles = CALLBACK_METHODS[name];
    if (!roles) throw new Unsupported(nameNode, `array method \`${name}\` is not in the verified subset`);

    const fn = args[0];
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) {
      throw new Unsupported(e, `\`${name}\` takes a callback written right here: \`${lib ? `${name}(xs, (x) => ...)` : `xs.${name}((x) => ...)`}\``);
    }
    if (!ts.isArrowFunction(fn) || fn.modifiers?.length) throw new Unsupported(fn, "callbacks are plain arrow functions: `(x) => ...`");
    if (ts.isBlock(fn.body)) {
      throw new Unsupported(fn.body, "a callback's body must be one expression, as in `(x) => x.price`; use a loop for more");
    }
    if (fn.parameters.length > roles.length) {
      throw new Unsupported(fn.parameters[roles.length]!, `\`${name}\`'s callback takes at most: ${roles.join(", ")}`);
    }
    const params = fn.parameters.map((p) => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) throw new Unsupported(p, "callback parameters are plain names");
      return p;
    });
    const want = name === "reduce" ? 2 : 1;
    if (args.length !== want) {
      throw new Unsupported(
        e,
        name === "reduce"
          ? "`reduce` needs a start value, `xs.reduce((acc, x) => ..., start)`: without one, an empty array throws"
          : lib
            ? `\`${name}\` takes the array and a callback, \`${name}(xs, (x) => ...)\``
            : `\`${name}\` takes only the callback`,
      );
    }

    const n = this.tempCounter++;
    const a = `a'${n}`;
    const i = `i'${n}`;
    // Inside the callback its parameter names mean the callback's parameters.
    const rename = new Map(c.rename);
    for (const p of params) rename.delete((p.name as ts.Identifier).text);
    const body: Ctx = { ...c, rename, allowMethodCall: false, inCallback: true };
    const bind = (p: ts.ParameterDeclaration | undefined, value: string, t: ts.Type) =>
      p ? `var ${dafnyName((p.name as ts.Identifier).text)}: ${this.dafnyTypeOf(t, p)} := ${value}; ` : "";
    const arrayType = this.dafnyTypeOf(arrT, arr);
    const lambda = (value: string, extra: ts.ParameterDeclaration[], skip: number) => {
      const [el, ix] = params.slice(skip);
      const binds = bind(el, `${a}[${i}]`, elemT) + (ix ? `var ${dafnyName((ix.name as ts.Identifier).text)}: int := ${i}; ` : "");
      const accs = extra.map((p) => `${dafnyName((p.name as ts.Identifier).text)}: ${this.dafnyTypeOf(this.checker.getTypeAtLocation(p.name), p)}`);
      return `(${[...accs, `${i}: int`].join(", ")}) requires 0 <= ${i} < |${a}| => ${binds}${value}`;
    };
    const head = `var ${a}: ${arrayType} := ${xs}; `;

    switch (name) {
      case "map": {
        const out = this.elementType(this.typeOf(e))!;
        // Typed, so the result is a sequence of the element type, not of its base type.
        const value = this.coerce(this.expr(fn.body, body), fn.body, out);
        return `(${head}seq<${this.dafnyTypeOf(out, fn.body)}>(|${a}|, ${lambda(value, [], 0)}))`;
      }
      case "filter": {
        const ix = `ix'${n}`;
        const k = `k'${n}`;
        // \`(x) => x !== undefined\` is a type guard: TS drops \`| undefined\` from
        // the result, so the kept elements are unwrapped, proved not \`undefined\`.
        const out = this.elementType(this.typeOf(e))!;
        const unwrap = this.isOptional(elemT) && !this.isOptional(out) ? ".TSV_value" : "";
        return (
          `(${head}var ${ix} := TSV_FilterIdx(${a}, ${lambda(this.boolExpr(fn.body, body), [], 0)}, |${a}|); ` +
          `seq(|${ix}|, (${k}: int) requires 0 <= ${k} < |${ix}| => ${a}[${ix}[${k}]]${unwrap}))`
        );
      }
      case "some":
      case "every":
      case "find":
      case "findIndex": {
        const f = { some: "TSV_AnyOf", every: "TSV_AllOf", find: "TSV_Find", findIndex: "TSV_FindIndex" }[name];
        const call = `${f}(${a}, ${lambda(this.boolExpr(fn.body, body), [], 0)})`;
        // On \`(T | undefined)[]\`, JS's find gives \`undefined\` both when nothing
        // matches and when the match is \`undefined\`: one level of TSV_Option.
        if (name === "find" && this.isOptional(elemT)) {
          const r = `r'${n}`;
          return `(${head}var ${r} := ${call}; if ${r}.TSV_Some? then ${r}.TSV_value else TSV_None)`;
        }
        return `(${head}${call})`;
      }
      case "toSorted": {
        // The comparator takes two elements, not an index: consistency is
        // about values, whichever positions they hold.
        const [pa, pb] = params;
        const t = this.dafnyTypeOf(elemT, fn);
        const x = `x'${n}`;
        const y = `y'${n}`;
        const binds =
          (pa ? `var ${dafnyName((pa.name as ts.Identifier).text)}: ${t} := ${x}; ` : "") +
          (pb ? `var ${dafnyName((pb.name as ts.Identifier).text)}: ${t} := ${y}; ` : "");
        const value = this.intExpr(fn.body, body);
        return this.mark(e, `TSV_SortBy<${t}>(${xs}, (${x}: ${t}, ${y}: ${t}) => ${binds}${value})`);
      }
      case "reduce": {
        const acc = params[0];
        const init = args[1]!;
        const accT = acc ? this.checker.getTypeAtLocation(acc.name) : this.typeOf(init);
        if (this.checker.isArrayType(accT) || (accT.isUnion() && accT.types.some((t) => this.checker.isArrayType(t)))) {
          throw new Unsupported(init, "`reduce` can't build an array (its length can't be proved for every accumulator); use `map`, `filter` or a loop");
        }
        const accs = acc ? [acc] : [];
        const value = this.coerce(this.expr(fn.body, body), fn.body, accT);
        const f = acc
          ? lambda(value, accs, 1)
          : `(acc'${n}: ${this.dafnyTypeOf(accT, init)}, ${i}: int) requires 0 <= ${i} < |${a}| => ${value}`;
        return `(${head}TSV_Reduce(${a}, ${f}, ${this.coerce(this.expr(init, c), init, accT)}))`;
      }
    }
    throw new Unsupported(nameNode, `array method \`${name}\` is not in the verified subset`);
  }

  /** The Dafny type for a TS type, as \`type()\` gives it for the type as written. */
  private dafnyTypeOf(t: ts.Type, at: ts.Node): string {
    const opt = this.isOptional(t);
    const parts = t.isUnion() ? t.types.filter((x) => !(x.flags & ts.TypeFlags.Undefined)) : [t];
    let inner: string;
    const named = opt ? undefined : t.aliasSymbol;
    const namedAlias = named && this.aliasFor(named);
    if (parts.every((x) => this.isBoolish(x))) inner = "bool";
    else if (parts.length >= 2 && parts.every((x) => x.isNumberLiteral())) {
      inner = namedAlias ?? this.numLitType(at, parts.map((x) => (x as ts.NumberLiteralType).value));
    } else if (parts.length >= 2 && parts.every((x) => x.isStringLiteral())) {
      inner = namedAlias ?? this.litType(parts.map((x) => (x as ts.StringLiteralType).value));
    } else if (parts.every((x) => this.isStringish(x))) inner = "JsString";
    else if (parts.every((x) => this.isNumberish(x))) {
      const ranges = parts.map((x) => this.rangeOf(x));
      inner = ranges.every((r) => r)
        ? this.intType(at, Math.min(...ranges.map((r) => r![0])), Math.max(...ranges.map((r) => r![1])))
        : "int";
    } else if (parts.length === 1 && this.checker.isArrayType(parts[0]!)) {
      inner = `JsArray<${this.dafnyTypeOf(this.elementType(parts[0]!)!, at)}>`;
    } else {
      const named = (opt ? undefined : t.aliasSymbol) ?? (parts.length === 1 ? (parts[0]!.aliasSymbol ?? parts[0]!.symbol) : undefined);
      const alias = named && this.aliasFor(named);
      if (alias) inner = alias;
      else {
        const info = this.shapes.get(this.recordShape(t, at));
        if (!info) throw new Unsupported(at, `type \`${this.checker.typeToString(t)}\` is not in the verified subset`);
        inner = this.q(info.module, info.local);
      }
    }
    return opt && !inner.startsWith("TSV_Option<") ? `TSV_Option<${inner}>` : inner;
  }

  /** The Dafny type a named TS type (a record, union, variant or Int alias) stands for. */
  private aliasFor(sym: ts.Symbol): string | undefined {
    const decl = sym.declarations?.[0];
    if (!decl || !(ts.isTypeAliasDeclaration(decl) || ts.isInterfaceDeclaration(decl))) return undefined;
    const name = this.typeDecls.get(decl);
    // Stored qualified; inside its own module the bare name is the one in scope.
    return name?.startsWith(`${this.module}.`) ? name.slice(this.module.length + 1) : name;
  }

  /** The element type of an array type. */
  private elementType(t: ts.Type): ts.Type | undefined {
    return this.checker.isArrayType(t) ? this.checker.getTypeArguments(t as ts.TypeReference)[0] : undefined;
  }

  private identifier(e: ts.Identifier, c: Ctx): string {
    if (this.isUndefinedLiteral(e)) return "TSV_None";
    const raw = this.rawIdentifier(e, c);
    // Narrowed by TS (\`if (x !== undefined)\`): read the value. Dafny proves
    // the read is safe, so a narrowing misread here can't make a proof wrong.
    const declared = this.declaredTypeOfName(e);
    const t = this.typeOf(e);
    if (this.isOptional(declared) && !this.isOptional(t) && !(t.flags & ts.TypeFlags.Undefined)) {
      return `${raw}.TSV_value`;
    }
    return raw;
  }

  /** The variable an identifier names; in `{ x }`, that is the variable `x`, not the field. */
  private symbolOf(e: ts.Identifier): ts.Symbol | undefined {
    const sym = ts.isShorthandPropertyAssignment(e.parent) && e.parent.name === e
      ? this.checker.getShorthandAssignmentValueSymbol(e.parent)
      : this.checker.getSymbolAtLocation(e);
    // An imported name: the declaration in the file it comes from.
    return sym && sym.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(sym) : sym;
  }

  /** The Dafny name of a variable, without unwrapping \`T | undefined\`. */
  private rawIdentifier(e: ts.Identifier, c: Ctx): string {
    const renamed = c.rename.get(e.text);
    if (renamed === ELEMENT_IN_INVARIANT) {
      throw new Unsupported(e, `\`${e.text}\` is the current element, which a loop invariant can't use: it must also hold after the last one; state it with the index, \`for (const [i, ${e.text}] of xs.entries())\` and \`xs[k]\` for k < i`);
    }
    if (renamed) return renamed;
    const decl = this.symbolOf(e)?.valueDeclaration;
    if (decl && this.specs.has(decl)) throw new Unsupported(e, `\`${e.text}\` is a spec function: it can only be called, and only in contracts`);
    // A binding element is a name from \`for (const [i, x] of xs.entries())\`, the only pattern translated.
    if (!decl || !(ts.isParameter(decl) || ts.isVariableDeclaration(decl) || (ts.isBindingElement(decl) && decl.getSourceFile() === this.sf))) {
      throw new Unsupported(e, `\`${e.text}\` is not in the verified subset`);
    }
    if (decl.getSourceFile() !== this.sf) {
      const module = this.consts.get(decl);
      if (!module || !ts.isIdentifier(decl.name)) {
        throw new Unsupported(e, `\`${e.text}\` is not a verified constant or function`);
      }
      return this.q(module, dafnyName(decl.name.text));
    }
    return dafnyName(e.text);
  }

  private binary(e: ts.BinaryExpression, c: Ctx): string {
    const K = ts.SyntaxKind;
    const op = e.operatorToken.kind;
    const arith: Partial<Record<ts.SyntaxKind, [string, string]>> = {
      [K.PlusToken]: ["TSV_Add", "+"],
      [K.MinusToken]: ["TSV_Sub", "-"],
      [K.AsteriskToken]: ["TSV_Mul", "*"],
    };
    if (op === K.PlusToken && (this.isStringish(this.typeOf(e.left)) || this.isStringish(this.typeOf(e.right)))) {
      if (!this.isStringish(this.typeOf(e.left)) || !this.isStringish(this.typeOf(e.right))) {
        throw new Unsupported(e, "`+` of a string and a non-string: use a template literal, `${a}${b}`");
      }
      const l = this.expr(e.left, c);
      const r = this.expr(e.right, c);
      return c.spec ? `(${l} + ${r})` : `TSV_Concat(${l}, ${r})`;
    }
    const a = arith[op];
    if (a) {
      const l = this.intExpr(e.left, c);
      const r = this.intExpr(e.right, c);
      // Specs are exact math (like SPARK's overflow-eliminated mode for assertions).
      // Dafny gives `xs[0] + 1` the element type of `xs`, and then wants the sum in its range.
      if (c.spec) return `((${l} as int) ${a[1]} ${r})`;
      if (op === K.AsteriskToken) return this.mul(e.left, l, e.right, r);
      return `${a[0]}(${l}, ${r})`;
    }
    if (op === K.SlashToken) {
      if (c.spec) throw new Unsupported(e, "use Math.floor(a / b) for division in contracts");
      return `TSV_Div(${this.intExpr(e.left, c)}, ${this.intExpr(e.right, c)})`;
    }
    if (op === K.PercentToken) return `TSV_Mod(${this.intExpr(e.left, c)}, ${this.intExpr(e.right, c)})`;
    const cmp: Partial<Record<ts.SyntaxKind, string>> = {
      [K.LessThanToken]: "<",
      [K.LessThanEqualsToken]: "<=",
      [K.GreaterThanToken]: ">",
      [K.GreaterThanEqualsToken]: ">=",
    };
    if (cmp[op]) return `(${this.intExpr(e.left, c)} ${cmp[op]} ${this.intExpr(e.right, c)})`;
    if (op === K.QuestionQuestionToken) {
      this.recordShape(this.typeOf(e), e);
      const a = this.asOption(e.left, c);
      if (this.isOptional(this.typeOf(e))) return `(if (${a}).TSV_Some? then ${a} else ${this.asOption(e.right, c)})`;
      return `(if (${a}).TSV_Some? then (${a}).TSV_value else ${this.expr(e.right, c)})`;
    }
    if (op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken) {
      const test = this.tagTest(e.left, e.right, c) ?? this.tagTest(e.right, e.left, c);
      if (test) return op === K.EqualsEqualsEqualsToken ? test : `!${test}`;
      const lt = this.typeOf(e.left);
      const rt = this.typeOf(e.right);
      const opt = (x: ts.Expression, t: ts.Type) =>
        this.isUndefinedLiteral(x) || this.isOptional(t) || (t.flags & ts.TypeFlags.Undefined) !== 0 ||
        this.isOptional(this.declaredTypeOfName(x));
      if (opt(e.left, lt) || opt(e.right, rt)) {
        const neg = op === K.ExclamationEqualsEqualsToken;
        const undef = this.isUndefinedLiteral(e.right) ? e.left : this.isUndefinedLiteral(e.left) ? e.right : undefined;
        if (undef) return `(${this.asOption(undef, c)}).${neg ? "TSV_Some?" : "TSV_None?"}`;
        // Dafny compares by value, JS compares arrays and records by reference.
        const base = (t: ts.Type) => (t.isUnion() ? t.types : [t]).filter((x) => !(x.flags & ts.TypeFlags.Undefined));
        const prim = (t: ts.Type) => base(t).every((x) => this.isNumberish(x) || this.isBoolish(x) || this.isStringish(x));
        if (!prim(lt) || !prim(rt)) {
          throw new Unsupported(e, "`===` is only supported on integers, booleans, strings and `undefined` (JS compares arrays and records by reference)");
        }
        return `(${this.asOption(e.left, c)} ${neg ? "!=" : "=="} ${this.asOption(e.right, c)})`;
      }
      // Strings compare by value in JS too.
      const prim = (t: ts.Type) => this.isNumberish(t) || this.isBoolish(t) || this.isStringish(t);
      // Dafny compares sequences by value, JS compares arrays by reference.
      if (!prim(lt) || !prim(rt)) {
        throw new Unsupported(e, "`===` is only supported on integers, booleans, strings and `undefined` (JS compares arrays and records by reference)");
      }
      const dop = op === K.EqualsEqualsEqualsToken ? "==" : "!=";
      return `(${this.expr(e.left, c)} ${dop} ${this.expr(e.right, c)})`;
    }
    if (op === K.EqualsEqualsToken || op === K.ExclamationEqualsToken) {
      throw new Unsupported(e.operatorToken, "use `===` / `!==`");
    }
    if (op === K.AmpersandAmpersandToken || op === K.BarBarToken) {
      const dop = op === K.AmpersandAmpersandToken ? "&&" : "||";
      return `(${this.boolExpr(e.left, c)} ${dop} ${this.boolExpr(e.right, c)})`;
    }
    if (op >= K.FirstAssignment && op <= K.LastAssignment) throw new Unsupported(e, "assignments are only allowed as statements");
    throw new Unsupported(e.operatorToken, `operator \`${e.operatorToken.getText(this.sf)}\` is not supported yet`);
  }

  /** tsverify's \`indexOf(s, t, from?)\` and \`lastIndexOf(s, t)\`, on strings or arrays: positions as \`Nat | undefined\`, never -1. */
  private libSearch(e: ts.CallExpression, lib: "indexOf" | "lastIndexOf", c: Ctx): string {
    const args = e.arguments;
    const max = lib === "indexOf" ? 3 : 2;
    if (args.length < 2 || args.length > max || args.some((a) => ts.isSpreadElement(a))) {
      throw new Unsupported(e, lib === "indexOf" ? "`indexOf` takes a string or array, what to look for and an optional start" : "`lastIndexOf` takes a string or array and what to look for");
    }
    const from = () => (args[2] ? this.intExpr(args[2], c) : "0");
    const arrT = this.typeOf(args[0]!);
    if (this.checker.isArrayType(arrT)) {
      const elemT = this.elementType(arrT)!;
      const parts = elemT.isUnion() ? elemT.types.filter((t) => !(t.flags & ts.TypeFlags.Undefined)) : [elemT];
      if (!parts.every((t) => this.isNumberish(t) || this.isBoolish(t) || this.isStringish(t))) {
        throw new Unsupported(e, `\`${lib}\` compares records and arrays by reference; it only works on arrays of integers, strings or booleans (use \`findIndex\`)`);
      }
      const xs = this.expr(args[0]!, c);
      const v = this.coerce(this.expr(args[1]!, c), args[1]!, elemT);
      if (lib === "lastIndexOf") return `TSV_ArrLastIndexOf(${xs}, ${v})`;
      return this.mark(e, `TSV_ArrIndexOf(${xs}, ${v}, ${from()})`);
    }
    const s = this.stringExpr(args[0]!, c);
    const t = this.stringExpr(args[1]!, c);
    if (lib === "lastIndexOf") return `TSV_LastIndexOfOpt(${s}, ${t})`;
    return this.mark(e, `TSV_IndexOfOpt(${s}, ${t}, ${from()})`);
  }

  /** The string methods whose JS meaning the prelude models exactly, for the arguments it allows. */
  private stringMethod(e: ts.CallExpression, callee: ts.PropertyAccessExpression, c: Ctx): string {
    if ((callee.questionDotToken && !this.chainOk.has(callee)) || e.questionDotToken) throw new Unsupported(e, "`?.` is not supported here: check for `undefined` first");
    const s = this.expr(callee.expression, c);
    const args = e.arguments;
    const name = callee.name.text;
    const n = (k: number) => {
      if (args.length !== k) throw new Unsupported(e, `\`${name}\` takes ${k} argument${k === 1 ? "" : "s"} here`);
    };
    switch (name) {
      case "charCodeAt":
        n(1);
        return `TSV_CodeAt(${s}, ${this.intExpr(args[0]!, c)})`;
      case "slice": {
        if (args.length < 1 || args.length > 2) throw new Unsupported(e, "`slice` takes a start and an optional end");
        const end = args[1] ? this.intExpr(args[1], c) : `|${s}|`;
        return `TSV_Slice(${s}, ${this.intExpr(args[0]!, c)}, ${end})`;
      }
      case "indexOf":
      case "lastIndexOf":
      case "search":
        throw new Unsupported(
          callee.name,
          `\`${name}\` returns -1 when nothing matches, a number that is easy to misuse (\`slice(-1)\` reads from the end); ` +
            `use \`${name === "search" ? "indexOf" : name}(s, t)\` from "tsverify", which returns \`Nat | undefined\`, or \`includes\`, \`startsWith\` or \`endsWith\``,
        );
      case "includes":
        n(1);
        return `(TSV_IndexOf(${s}, ${this.stringExpr(args[0]!, c)}, 0) >= 0)`;
      case "startsWith":
        n(1);
        return `TSV_StartsWith(${s}, ${this.stringExpr(args[0]!, c)})`;
      case "endsWith":
        n(1);
        return `TSV_EndsWith(${s}, ${this.stringExpr(args[0]!, c)})`;
      case "padStart":
      case "padEnd": {
        if (args.length < 1 || args.length > 2) throw new Unsupported(e, `\`${name}\` takes a length and an optional fill`);
        const fill = args[1] ? this.stringExpr(args[1], c) : "[32]"; // JS pads with " " by default
        return this.mark(e, `TSV_${name === "padStart" ? "PadStart" : "PadEnd"}(${s}, ${this.intExpr(args[0]!, c)}, ${fill})`);
      }
    }
    throw new Unsupported(callee.name, `string method \`${name}\` is not in the verified subset`);
  }

  private call(e: ts.CallExpression, c: Ctx): string {
    const inner: Ctx = { ...c, allowMethodCall: false };
    const callee = e.expression;
    const lib = this.libCall(e);
    if (lib === "forall" || lib === "exists") {
      if (!c.spec) throw new Unsupported(e, `${lib}(...) is only allowed in contracts`);
      const fn = this.oneArg(e);
      if (!ts.isArrowFunction(fn) || ts.isBlock(fn.body) || fn.parameters.length === 0) {
        throw new Unsupported(fn, `${lib} takes an arrow function: ${lib}((k: number) => condition)`);
      }
      const bound = fn.parameters.map((p) => {
        if (!ts.isIdentifier(p.name)) throw new Unsupported(p, "unsupported parameter");
        const t = !p.type || p.type.kind === ts.SyntaxKind.NumberKeyword ? "int" : this.type(p.type);
        return `${dafnyName(p.name.text)}: ${t}`;
      });
      return `(${lib} ${bound.join(", ")} :: ${this.boolExpr(fn.body, inner)})`;
    }
    if (lib === "implies") {
      if (!c.spec) throw new Unsupported(e, "implies(...) is only allowed in contracts");
      const [a, b] = e.arguments;
      if (!a || !b || e.arguments.length !== 2) throw new Unsupported(e, "implies takes two arguments");
      return `(${this.boolExpr(a, inner)} ==> ${this.boolExpr(b, inner)})`;
    }
    if (lib === "indexOf" || lib === "lastIndexOf") return this.libSearch(e, lib, inner);
    if (lib === "isCharBoundary") {
      const [str, k] = e.arguments;
      if (!str || !k || e.arguments.length !== 2) throw new Unsupported(e, "`isCharBoundary` takes a string and a position, `isCharBoundary(s, k)`");
      return `!TSV_SplitsPair(${this.stringExpr(str, inner)}, ${this.intExpr(k, inner)})`;
    }
    if (lib === "findIndex") {
      const [arr, ...rest] = e.arguments;
      if (!arr || !this.checker.isArrayType(this.typeOf(arr))) throw new Unsupported(e, "`findIndex` takes an array and a callback, `findIndex(xs, (x) => ...)`");
      return this.arrayMethod(e, "findIndex", e.expression, arr, rest, this.expr(arr, inner), inner, true);
    }
    if (lib === "spec") throw new Unsupported(e, "`spec` declares a top-level constant: `const f = spec((x: T): number => ...)`");
    if (lib) throw new Unsupported(e, `${lib}(...) is only allowed as a statement`);

    const sp = this.specFunction(callee);
    if (sp) {
      if (!c.spec) throw new Unsupported(e, `\`${sp.tsName}\` is a spec function: it only exists in contracts, JS never computes it`);
      const args = e.arguments.map((a, i) => {
        const p = sp.arrow.parameters[i]?.type;
        return this.coerce(this.expr(a, inner), a, p && this.checker.getTypeFromTypeNode(p));
      });
      return `${this.q(sp.module, sp.name)}(${args.join(", ")})`;
    }

    const fi = this.userFunction(callee);
    if (fi) {
      if (fi.mode === "method") {
        if (c.spec) {
          throw new Unsupported(e, `${fi.decl.name!.text} has loops or mutation, so it can't be used in a contract`);
        }
        if (c.inCallback) {
          throw new Unsupported(e, `a callback can't call ${fi.decl.name!.text}, which has loops or mutation; use a loop instead`);
        }
        if (!c.allowMethodCall) {
          throw new Unsupported(e, `call ${fi.decl.name!.text}(...) as its own statement: \`const x = ${fi.decl.name!.text}(...)\``);
        }
      }
      const params = fi.decl.parameters.map((p) => (p.type ? this.checker.getTypeFromTypeNode(p.type) : undefined));
      return `${this.q(fi.module, fi.name)}(${e.arguments.map((a, i) => this.coerce(this.expr(a, inner), a, params[i])).join(", ")})`;
    }

    if (ts.isPropertyAccessExpression(callee) && this.isStringish(this.typeOf(callee.expression))) {
      return this.stringMethod(e, callee, inner);
    }
    if (ts.isPropertyAccessExpression(callee) && this.checker.isArrayType(this.typeOf(callee.expression))) {
      if ((callee.questionDotToken && !this.chainOk.has(callee)) || e.questionDotToken) throw new Unsupported(e, "`?.` is not supported here: check for `undefined` first");
      const xs = this.expr(callee.expression, inner);
      if (callee.name.text === "slice" && e.arguments.length >= 1 && e.arguments.length <= 2) {
        const end = e.arguments[1] ? this.intExpr(e.arguments[1], inner) : `|${xs}|`;
        return `TSV_ArrSlice(${xs}, ${this.intExpr(e.arguments[0]!, inner)}, ${end})`;
      }
      if (callee.name.text === "push") throw new Unsupported(e, "`push` is only allowed as a statement");
      return this.arrayMethod(e, callee.name.text, callee.name, callee.expression, e.arguments, xs, inner);
    }
    if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && callee.expression.text === "Math") {
      const name = callee.name.text;
      const args = e.arguments;
      if (name === "floor" && args.length === 1) {
        let arg = args[0]!;
        while (ts.isParenthesizedExpression(arg)) arg = arg.expression;
        if (ts.isBinaryExpression(arg) && arg.operatorToken.kind === ts.SyntaxKind.SlashToken) {
          return this.mark(arg, `TSV_FloorDiv(${this.intExpr(arg.left, inner)}, ${this.intExpr(arg.right, inner)})`);
        }
        return this.intExpr(arg, inner); // floor of an integer is itself
      }
      if (name === "abs" && args.length === 1) return `TSV_Abs(${this.intExpr(args[0]!, inner)})`;
      if ((name === "min" || name === "max") && args.length === 2) {
        const f = name === "min" ? "TSV_Min" : "TSV_Max";
        return `${f}(${this.intExpr(args[0]!, inner)}, ${this.intExpr(args[1]!, inner)})`;
      }
    }
    throw new Unsupported(
      e,
      `call to \`${callee.getText(this.sf)}\` is not in the verified subset (no spec for it)`,
    );
  }
}
