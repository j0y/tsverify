// Constructs outside the verified subset are rejected before any proof runs.
import { type Int, type Nat, type SafeInt, decreases, findIndex, indexOf, invariant, requires } from "tsverify";
import { half } from "./caller.ts"; // expect: verified code may only import from "tsverify" and other *.verified.ts files
import { Qty } from "./records.verified.ts";

export function parse(s: string): SafeInt {
  return JSON.parse(s); // expect: call to `JSON.parse` is not in the verified subset
}

export function float(x: number): SafeInt { // expect: plain `number` is not allowed
  return x as SafeInt;
}

export function truthy(x: SafeInt): SafeInt {
  if (x) return 1 as SafeInt; // expect: condition must be a boolean
  return 0 as SafeInt;
}

export function push(xs: SafeInt[]): SafeInt { // expect: use `readonly T[]` here
  return xs.length as SafeInt;
}

export function random(): SafeInt {
  return Math.round(Math.random()) as SafeInt; // expect: `Math.round` is not in the verified subset
}

export function looseEq(a: SafeInt, b: SafeInt): boolean {
  return a == b; // expect: use `===`
}

export function needsPositive(x: SafeInt): SafeInt {
  requires(x > 0); // expect: exported functions are called from unverified code
  return x;
}

export function either(x: Int<0, 1> | Int<5, 6>): SafeInt { // expect: unions are only supported as `T | undefined`
  return x as SafeInt;
}

export function nullable(x: SafeInt | null): SafeInt { // expect: unions are only supported as `T | undefined`
  return x ?? (0 as SafeInt);
}

export function bumpMaybe(x: SafeInt | undefined): SafeInt | undefined {
  let y = x;
  if (y !== undefined) y++; // expect: `++`/`--` on a `T | undefined` variable
  return y;
}

// A valid Nat like 1_000_000 would overflow the JS call stack, though it terminates.
export function countDown(n: Nat): Nat {
  if (n === 0) return 0 as Nat;
  const r = countDown((n - 1) as Nat); // expect: `countDown` calls itself: recursion is not in the verified subset
  return r;
}

export function isEven(n: Nat): boolean {
  if (n === 0) return true;
  const r = isOdd((n - 1) as Nat); // expect: `isOdd` calls back into `isEven`
  return r;
}

function isOdd(n: Nat): boolean {
  if (n === 0) return false;
  const r = isEven((n - 1) as Nat); // expect: `isEven` calls back into `isOdd`
  return r;
}

export function measured(n: Nat): Nat {
  decreases(n); // expect: `decreases` on a function is for recursion
  return n;
}

export type Point = { readonly x: SafeInt; readonly y: SafeInt };
export type Pair = { readonly x: SafeInt; readonly y: SafeInt };

export type Loose = { x: SafeInt }; // expect: record fields must be `readonly`
export type Maybe = { readonly x?: SafeInt }; // expect: optional fields (`?:`) are not supported
export type Tree = { readonly kids: readonly Tree[] }; // expect: recursive records are not in the subset

export function inline(p: { readonly x: SafeInt }): SafeInt { // expect: name the record type
  return p.x;
}

export function samePoint(a: Point, b: Point): boolean {
  return a === b; // expect: JS compares arrays and records by reference
}

export function sameMaybe(a: readonly Nat[] | undefined, b: readonly Nat[] | undefined): boolean {
  return a === b; // expect: JS compares arrays and records by reference
}

export function asPair(p: Point): Pair {
  return p; // expect: a `Point` can't be used as a `Pair`
}

export function untyped(): SafeInt {
  const p = { x: 1 as SafeInt, y: 2 as SafeInt }; // expect: give the record a type
  return p.x;
}

export type Op =
  | { readonly kind: "add"; readonly n: SafeInt }
  | { readonly kind: "neg" };

export type Named = Point | { readonly kind: "z" }; // expect: `Point` has no tag, so it can't be a variant

export type Untagged =
  | { readonly kind: "a"; readonly n: SafeInt } // expect: a union of records needs a tag
  | { readonly kind: "a"; readonly m: SafeInt };

export function onBool(b: boolean): SafeInt {
  switch (b) { // expect: `switch` is only supported on strings, integers and a tagged union's tag
    default:
      return 0 as SafeInt;
  }
}

export function fallThrough(op: Op): SafeInt {
  let r = 0 as SafeInt;
  switch (op.kind) {
    case "add": // expect: end each `case` with `break`, `return` or `throw`
      r = op.n;
    case "neg":
      r = 0 as SafeInt;
  }
  return r;
}

export function earlyBreak(op: Op, x: boolean): SafeInt {
  switch (op.kind) {
    case "add":
      if (x) break; // expect: `break` inside a `case` is only supported as its last statement
      return op.n;
  }
  return 0 as SafeInt;
}

export function copyAny(op: Op): Op {
  return { ...op }; // expect: known to be one variant
}

export function retag(op: Op): Op {
  if (op.kind !== "add") return op;
  return { ...op, kind: "neg" }; // expect: a copy keeps its variant
}

export function unverifiedConst(): SafeInt {
  return half as SafeInt; // expect: `half` is not a verified constant or function
}

export function door(): boolean {
  return Qty.is(1); // expect: call to `Qty.is` is not in the verified subset
}

export function stringPlusInt(s: string, n: SafeInt): string {
  return s + n; // expect: `+` of a string and a non-string
}

export function lower(s: string): string {
  return s.toLowerCase(); // expect: string method `toLowerCase` is not in the verified subset
}

export function maybeInTemplate(x: SafeInt | undefined): string {
  return `${x}`; // expect: only strings, integers and booleans can go in a template literal
}

export type Ping = { readonly kind: "ping" };
export type Pong = { readonly kind: "pong" };
export type Net = Ping | Pong;
export type Echo = Ping | { readonly kind: "echo" }; // expect: `Ping` is already a variant of `Net`

export type WithInt = { readonly kind: "n" } | SafeInt; // expect: a union's variants are records

export type Link = { readonly kind: "link"; readonly next: Link | undefined }; // expect: recursive records are not in the subset
export type End = { readonly kind: "end" };
export type Chain = Link | End;

function firstOf(xs: readonly Nat[]): readonly Nat[] {
  return xs.slice(0, 0);
}

export function aliases(): Nat {
  const out: Nat[] = [];
  const other = out; // expect: `out` is a `T[]` that this function changes
  out.push(1 as Nat);
  const back = firstOf(out); // expect: `out` is a `T[]` that this function changes
  return (other.length + back.length) as Nat;
}

export function notFresh(xs: readonly Nat[]): Nat {
  const copy: Nat[] = firstOf(xs) as Nat[]; // expect: a `T[]` must start as a new array
  return copy.length as Nat;
}

export function pushValue(): Nat {
  const out: Nat[] = [];
  const n = out.push(1 as Nat); // expect: `push` is only allowed as a statement
  return n as Nat;
}

export function whereIs(xs: readonly Nat[]): SafeInt {
  return xs.findIndex((x) => x > 3) as SafeInt; // expect: `findIndex` returns -1 when nothing matches
}

export function posOf(xs: readonly Nat[], v: Nat): SafeInt {
  return xs.indexOf(v) as SafeInt; // expect: `indexOf` returns -1 when nothing matches
}

export function blockBody(xs: readonly Nat[]): readonly Nat[] {
  return xs.filter((x) => { return x > 1; }); // expect: a callback's body must be one expression
}

function isBig(x: Nat): boolean {
  return x > 10;
}

export function namedCallback(xs: readonly Nat[]): readonly Nat[] {
  return xs.filter(isBig); // expect: `filter` takes a callback written right here
}

export function applyTwice(f: (x: Nat) => Nat, x: Nat): Nat { // expect: functions can't be passed around in verified code
  return f(f(x));
}

export function noStart(xs: readonly Nat[]): Nat {
  return xs.reduce((a, b) => Math.max(a, b) as Nat); // expect: `reduce` needs a start value
}

export function wholeArray(xs: readonly Nat[]): readonly boolean[] {
  return xs.map((x, i, all) => all.length > i); // expect: callback takes at most: element, index
}

export function containsRecord(xs: readonly Point[], p: Point): boolean {
  return xs.includes(p); // expect: `includes` compares records and arrays by reference
}

function loops(x: Nat): Nat {
  let n = 0;
  while (n < x) n++;
  return n as Nat;
}

export function callsMethod(xs: readonly Nat[]): readonly Nat[] {
  return xs.map((x) => loops(x)); // expect: a callback can't call loops, which has loops or mutation
}

export function sorted(xs: readonly Nat[]): readonly Nat[] {
  const copy: Nat[] = [...xs];
  return copy.sort((a, b) => a - b); // expect: `sort` changes the array in place
}

export function collect(xs: readonly Nat[]): readonly Nat[] {
  return xs.reduce((acc: readonly Nat[], x) => [...acc, x], [] as readonly Nat[]); // expect: `reduce` can't build an array
}

export function spaceAt(s: string): SafeInt {
  return s.indexOf(" ") as SafeInt; // expect: `indexOf` returns -1 when nothing matches
}

export function lastSpace(s: string): SafeInt {
  return s.lastIndexOf(" ") as SafeInt; // expect: use `lastIndexOf(s, t)` from "tsverify", which returns `Nat | undefined`
}

export function rowAt(items: readonly (readonly Qty[])[], wanted: readonly Qty[]): Nat | undefined {
  return indexOf(items, wanted); // expect: `indexOf` compares records and arrays by reference
}

export function overThree(x: Nat): boolean {
  return x > 3;
}

export function firstOverThree(xs: readonly Nat[]): Nat | undefined {
  return findIndex(xs, overThree); // expect: `findIndex` takes a callback written right here: `findIndex(xs, (x) => ...)`
}

export function key(line: string): string {
  return line.slice(0, indexOf(line, "=")); // expect: this may be `undefined`, where an integer is needed: check for `undefined` first
}

export function asStrings(xs: readonly Nat[]): readonly Nat[] {
  return xs.toSorted(); // expect: `toSorted()` without a comparator compares elements as strings
}

export function codePoints(s: string): Nat {
  let n = 0;
  for (const ch of s) n++; // expect: `for…of` on a string walks code points
  return n as Nat;
}

export function walkWhileGrowing(xs: readonly Nat[]): readonly Nat[] {
  const out: Nat[] = [...xs];
  for (const x of out) out.push(x); // expect: the loop changes `out` while walking it
  return out;
}

export function elementInInvariant(xs: readonly Nat[]): Nat {
  let m = 0;
  for (const x of xs) {
    invariant(m <= x); // expect: `x` is the current element, which a loop invariant can't use
    m = x;
  }
  return m as Nat;
}

export function withDefault(p: Point): SafeInt {
  const { x = 5 as SafeInt } = p; // expect: defaults in destructuring are not supported
  return x;
}

export function joinMaybe(xs: readonly (string | undefined)[]): string {
  return xs.join(); // expect: `join` works on arrays of strings, integers or booleans
}
