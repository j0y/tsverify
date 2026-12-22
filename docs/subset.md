# The subset

What a `*.verified.ts` file may contain. Anything else is reported as outside
the subset, never silently skipped.

Types: `Int<Lo, Hi>` with any safe-integer bounds (plus `SafeInt` and
`Nat`), `boolean`, `string`, unions of string or number literals
(`"km" | "mi"`, `0 | 90 | 180 | 270`; `1 | 2 | 3` is `Int<1, 3>`),
`readonly T[]`, readonly records, tagged unions of records, and
`T | undefined` of those (no other unions, no `null`).
Statements: `const`/`let`, assignment, `+=` etc., `++`, `if`, `switch` (on a
string, an integer or a union's tag), `while`, `for`, `for (const x of xs)`
and `for (const [i, x] of xs.entries())` over arrays, `break`, `return` (also
bare `return;` and falling off the end in a `T | undefined` function, as in
JS), `throw`. Expressions: integer, string and array literals (spreads of
arrays allowed, no holes), `xs.slice(i, j)`, array callbacks (below), `xs.includes(v)`, template literals, `undefined`, arithmetic, comparisons,
`=== undefined`, `??`, `as Int<…>`, record literals and `r.field`. `===`
only compares integers, booleans, strings and `undefined`: JS compares arrays
and records by reference. Calls: functions in the same
file or imported from another verified file, `Math.floor/abs/min/max`.

## Loops

A loop needs `invariant`s for what the proof must carry from one iteration
to the next. In a `for…of` loop the index is the count of elements done so
far, so state progress with `entries()`:

```ts
let n = 0;
for (const [i, t] of todos.entries()) {
  invariant(0 <= n && n <= i);
  if (t.done) n++;
}
```

The element (`t`) can't appear in an invariant, which must also hold after
the last one. JS walks the live array, so a loop that `push`es to the array it
walks is rejected (it could walk on forever); `for…of` on a string is too, as it
walks code points while `length` and `s[i]` count code units.

## Spec functions

To prove what a loop computes, say it in a contract. A spec function is a
definition for contracts only, so it may call itself:

```ts
const sum = spec((xs: readonly Points[], n: number): number => {   // of the first n
  requires(0 <= n && n <= xs.length);
  return n === 0 ? 0 : sum(xs, n - 1) + xs[n - 1];
});

export function total(xs: readonly Points[]): Total | undefined {
  ensures((r: Total | undefined) => r === undefined || r === sum(xs, xs.length));
  if (xs.length > 1000) return undefined;
  let t: Total = 0 as Total;
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length && t <= i * 1000);
    invariant(t === sum(xs, i));
    t = (t + xs[i]) as Total;
  }
  return t;
}
```

- `number` in its signature is any integer, with no overflow. It returns an
  integer or a boolean, and its body is `const`, `if` and `return`, which may
  start with `requires`, `ensures` and `decreases`. It can be exported to
  other verified files.
- It is proved to terminate; when Dafny can't tell why, add `decreases(...)`.
- It is a definition, not a check: a wrong one proves the wrong thing, so
  read it as carefully as an `ensures`.
- JS never runs it. Verified code may only call it in contracts; unverified
  code must not call it either, as it gets `undefined` there; the
  [lint rules](lint.md) report such calls.
- When the solver needs a fact by induction, prove it with a loop in a
  function of its own and call that: `pushAdds` in
  `examples/specs.verified.ts`, which splits a bill with no cent lost.

JS evaluates `requires(c)`, `invariant(c)` and `assert(c)`, and ignores the
result. `invariant(() => c)` never runs. It is needed where evaluating `c`
could throw, as in `implies(i > 0, xs[i - 1].ok)`, whose second part JS reads
even when `i` is 0; tsverify reports those.

## Building arrays

Parameters, fields and results are `readonly T[]`. To build an array, either
write it as a value (`[...todos, todo]`, `[...xs.slice(0, i), ...xs.slice(i + 1)]`)
or fill a local `T[]` and return it:

```ts
export function open(todos: readonly Todo[]): readonly Todo[] {
  ensures((r: readonly Todo[]) => r.length <= todos.length);
  const out: Todo[] = [];
  for (let i = 0; i < todos.length; i++) {
    invariant(0 <= i && i <= todos.length);
    invariant(out.length <= i);
    if (!todos[i].done) out.push(todos[i]);
  }
  return out;
}
```

A local `T[]` starts as an array literal and changes with `push` (as a
statement) and `xs[i] = v`. JS arrays are shared by reference, so it may
never get a second name: it can be read, spread (`[...xs]` copies it),
returned, or passed to a function whose result can't contain an array.
Storing it in another variable, a record or another array is rejected, and
so are `T[]` constants, parameters, fields and nested `T[][]`.

## Callbacks

`map`, `filter`, `some`, `every`, `find`, `reduce` and `toSorted`, and
`findIndex` from `"tsverify"`, take a callback written right where it is used, as an arrow function with one expression
as its body:

```ts
lines.map((l) => (l.qty * l.price) as Int<0, 100_000_000>)
lines.filter((l) => l.qty > 0)
lines.find((l) => l.sku === sku)                 // Line | undefined
findIndex(lines, (l) => l.sku === sku)           // Nat | undefined, never -1
lines.toSorted((a, b) => a.price - b.price)      // a sorted copy
xs.reduce((n: Int<0, 10_000>, l) => Math.min(n + l.qty, 10_000) as Int<0, 10_000>, 0 as Int<0, 10_000>)
```

- The callback is proved for each element, knowing which element it is:
  an overflow or a bad index inside it is an error like anywhere else.
  Contracts see what it did: `map` keeps the length, `filter`'s results all
  passed the test, `find`'s result passed it, `findIndex`'s index passed it
  and no earlier one did, and `every` holds afterwards.
- Callbacks are pure: no assignments, `++` or `push` inside, and they can't
  call a function with loops. They may read variables around them.
- They take the element and its index, not the array (`(x, i) => ...`).
- `reduce` needs a start value: without one an empty array throws. Its
  callback is proved for *every* accumulator of the accumulator's type, so
  give that type a range and keep the result in it (`Math.min(…, cap)`); an
  unbounded sum doesn't prove, because it could overflow. It can't build
  arrays.
- `xs.filter((x) => x !== undefined)` narrows `(T | undefined)[]` to `T[]`,
  as in TS; each kept element is proved present.
- `includes` works on arrays of integers, strings and booleans. On records
  and arrays it compares references, as `===` does.
- Functions can't be passed around: a parameter, field or constant of
  function type is rejected, so `xs.filter(isValid)` must be
  `xs.filter((x) => isValid(x))`. Unverified code could otherwise pass a
  callback that throws or never returns.
- `indexOf(xs, v, from?)` and `lastIndexOf(xs, v)` from `"tsverify"` find a
  value in an array of integers, strings or booleans, as `Nat | undefined`;
  `from` is proved `0 <= from <= length`. The position holds `v`, and no
  earlier (for `lastIndexOf`, later) one does. The methods `xs.findIndex`,
  `xs.indexOf` and `xs.lastIndexOf` are rejected, as [on strings](#strings).
- `toSorted` needs a comparator: without one, JS compares elements as
  strings (`[10, 9, 1]` gives `[1, 10, 9]`). The comparator is proved
  *consistent* for every pair of values of the element type: `cmp(a, b)` and
  `cmp(b, a)` have opposite signs (0 when equal), and `cmp(a, b) <= 0`,
  `cmp(b, c) <= 0` give `cmp(a, c) <= 0`. JS leaves the order of an
  inconsistent comparator (`() => 1`, a tie-break returning `1`) to the
  engine; with a consistent one, its stable sort has one result, which is
  what the proof models. Subtracting is proved not to overflow, or compare
  instead: `a < b ? -1 : a > b ? 1 : 0`. Contracts see the order:
  `r[k].price <= r[k + 1].price`. `toSorted` is ES2023 (Node 20, browsers
  since 2023).
- Not in the subset: `findLastIndex`; `sort` (it changes the array in place:
  use `toSorted`), `reverse` and the other methods that change the array; `forEach` (use a loop); and callbacks with
  `{ ... }` bodies (use a loop).

## Imports

Verified files import only from `"tsverify"` and other `*.verified.ts`
files, with named imports: types, records, unions, constants and functions.
A file's proof relies on the contracts of what it imports, so proving a file
proves the verified files it imports too, in the same run. Verified files
may not import each other in a cycle.

## Records and unions

Records are named types whose fields are all `readonly`:

```ts
export type Item = { readonly id: Nat; readonly qty: Qty; readonly price: Cents };
export interface Cart { readonly items: readonly Item[]; readonly coupon: Int<0, 100> | undefined }

const item: Item = { id, qty: 1 as Qty, price };   // every field, in any order
return { ...item, qty: (item.qty + 1) as Qty };     // a copy with `qty` replaced
```

A record literal needs its type from context (an annotation, a parameter or
the return type), and a spread must come first. Not supported: optional fields
(`x?:`; write `x: T | undefined`), inline record types, `extends`, generics,
and recursive records, since an unverified caller could
pass a cycle and a loop walking it would never end. TypeScript lets a record
with extra fields, or another record of the same shape, stand in for a
record; verified code may not, and must build a new value of the right type.

A union of string literals is a set of strings: its values are strings to
`===`, `switch`, templates and `slice`, and a `switch` that covers every case
needs no `default`. A `string` becomes one by a cast the verifier proves,
and data from outside by a checker:

```ts
export type Unit = "km" | "mi";
export const Unit = union(literal("km"), literal("mi"));   // Unit.from(x)

export function unitOf(s: string): Unit | undefined {
  return s === "km" || s === "mi" ? (s as Unit) : undefined;   // proved
}
```

`?.` reads through a value that may be `undefined`: `c.address?.city`,
`c.tags?.length`, `c.tags?.find(...)`. If it is `undefined`, so is the whole
chain, as in JS; a field that is itself `T | undefined` isn't wrapped twice.
Not on a union's tag, and not `f?.()`.

`const { name, address: addr } = c` reads fields (of a record, or a union
variant TypeScript has narrowed to). `const [first, second] = xs` reads
elements, each proved in range like `xs[i]`: plain TS gives `undefined`,
typed as the element, on a short array. `const [head, ...rest] = xs` is
`xs.slice(1)`. Not supported: defaults (`{ x = 5 }`: write `r.x ?? 5`),
nested patterns, object `...rest`, and destructuring with `let`.

Tagged unions list their variants inline; the tag is the field each variant
gives a different string (any name, usually `kind` or `type`):

```ts
export type Action =
  | { readonly kind: "inc" }
  | { readonly kind: "setStep"; readonly step: Int<1, 10> }
  | { readonly kind: "set"; readonly to: Nat };

export function reduce(state: Counter, action: Action): Counter {
  switch (action.kind) {
    case "inc": return { ...state, count: Math.min(state.count + state.step, 99) as Count };
    case "setStep": return { ...state, step: action.step };
    case "set": return action.to > 99 ? state : { ...state, count: action.to as Count };
  }
}
```

The tag is only compared with a string (`a.kind === "set"`) or switched on;
a variant's other fields are read once TypeScript has narrowed to it, and the
proof checks that narrowing again. `{ kind: "set", to }` builds a variant;
`{ ...a, to }` copies a narrowed one and may not change its tag. Each `case`
ends in `break`, `return` or `throw` (empty cases share the next body), and
`default` comes last.

Variants can also be named records or interfaces declared in the same file:

```ts
export type Move = { readonly kind: "move"; readonly dx: Int<-10, 10> };
export interface Reset { readonly kind: "reset" }
export type Event = Move | Reset;

export function nudge(box: Box, m: Move): Box { … }   // takes one variant
// in a `switch (e.kind)`, `case "move": return nudge(box, e);` passes the narrowed `e`
```

A `Move` is an `Event` wherever one is expected, and an `Event` narrowed to
`"move"` is a `Move`. A record can be a variant of one union only.

## Recursion and narrowing

No recursion, direct or mutual, outside spec functions: Dafny can prove that recursion terminates,
but not that it fits in the JS call stack, so a valid input could still
throw `RangeError: Maximum call stack size exceeded`. Use a loop.

`T | undefined` follows TypeScript's narrowing: after
`if (x === undefined) return …;`, `x` is a `T`. TypeScript doesn't keep that
narrowing inside a `forall` arrow for a `let` variable that the loop
reassigns; write `x ?? 0` there instead.

## Strings

Strings are sequences of UTF-16 code units, which is what JS `length`,
indexes and `charCodeAt` count (an emoji is two). Supported, with JS's exact
meaning:

| | |
|---|---|
| `s.length`, `s.charCodeAt(i)` | `i` proved in range (JS would give `NaN`) |
| `s[i]` | `i` proved in range (JS would give `undefined`), and not half a character, unless only compared (`===`, `!==`, `switch`) |
| `a + b`, `s += t`, `` `${x}` `` | proved under the length limit; template pieces are strings, Ints (decimal, as JS prints them) and booleans |
| `s.slice(start, end?)` | proved `0 <= start <= end <= length` (JS clamps, and counts negative indexes from the end), and not cutting a character in half |
| `s.includes(t)`, `s.startsWith(t)`, `s.endsWith(t)`, `===` | |
| `s.padStart(n, fill?)`, `s.padEnd(n, fill?)` | proved under the length limit, and not cutting the repeated fill in the middle of a character (a fill of plain characters, like `" "` or `"0"`, always passes) |
| `xs.join(sep?)` | on arrays of strings, Ints and booleans (JS writes `undefined` as `""` and records as `"[object Object]"`); proved under the length limit, which a check bounding the count and every element proves: `if (xs.length > 20 \|\| !xs.every((t) => t.length <= 30)) return undefined;` |
| `indexOf(s, t, from?)`, `lastIndexOf(s, t)` from `"tsverify"` | return `Nat \| undefined`; `from` proved `0 <= from <= length` |
| `isCharBoundary(s, k)` from `"tsverify"` | whether a cut at `k` keeps every character whole |

An emoji, and any other character past U+FFFF, is two code units (a
surrogate pair). Cutting between them leaves half a character on each side,
which shows as garbage, so verified code never does: `slice` and `s[i]` are
proved to cut at a character boundary. Cuts next to a found ASCII character
(`indexOf(s, "=")`), at 0 and at the length prove without help; elsewhere
check `isCharBoundary`, as Rust's `str::is_char_boundary`:

```ts
export function truncate(s: string, n: Nat): string {
  if (n >= s.length) return s;
  return isCharBoundary(s, n) ? s.slice(0, n) : s.slice(0, n - 1);
}
```

Strings that arrive with half a character already in them pass through as
they are. Grapheme clusters (a letter and its accent, a family emoji) are
not kept together: their rules change with each Unicode version and engine.

The methods `s.indexOf`, `s.lastIndexOf` and `s.search` return -1 when
nothing matches, and `slice(-1)` and `at(-1)` read that as "from the end", so verified
files use the functions instead. A position `i` they return is proved to
hold `t`, with no earlier (for `lastIndexOf`, later) match, so `s.slice(0, i)`
and `s.slice(i + t.length)` prove without help:

```ts
import { indexOf } from "tsverify";

export function setting(s: string): Setting | undefined {
  const i = indexOf(s, "=");
  if (i === undefined) return undefined;
  return { key: s.slice(0, i), value: s.slice(i + 1) };
}
```

Also not supported: `<` on strings, case conversion and anything locale- or
Unicode-table-dependent (`toUpperCase("ß")` is `"SS"`), `trim`, `split`,
`replace`, regular expressions, `Number(s)` / `parseInt` (parse digits with
`charCodeAt`, as in `examples/strings.verified.ts`), and `+` between a string
and a number (use a template).
