// Deliberate bugs. Each one is marked with an `expect:` comment holding part of
// the error the verifier must report on that line; no other line may get one.
import { type Int, type Nat, type SafeInt, ensures, findIndex, indexOf, invariant, isCharBoundary, requires } from "tsverify";
import { addOne, type Item } from "./records.verified.ts";

export type Percent = Int<0, 100>;
export type Cents = Int<-10_000_000_000, 10_000_000_000>;
export type Celsius = Int<-90, 60>;

export function avgFraction(a: Percent, b: Percent): Percent {
  return ((a + b) / 2) as Percent; // expect: fraction
}

export function getUnchecked(xs: readonly Percent[], i: Nat): Percent {
  return xs[i]; // expect: index may be out of range
}

export function bump(p: Percent): Percent {
  return (p + 1) as Percent; // expect: outside Percent (Int<0, 100>)
}

export function sumUnbounded(xs: readonly Cents[]): Nat {
  let total = 0;
  for (let i = 0; i < xs.length; i++) {
    total += xs[i]; // expect: safe integer range
  }
  return total as Nat; // expect: outside Nat (Int<0, 9007199254740991>)
}

export function divide(a: Cents, b: Int<-1000, 1000>): Cents {
  if (b === 0) throw new RangeError("division by zero"); // expect: `throw` may be reachable
  return Math.floor(a / b) as Cents; // expect: divisor may be zero or negative
}

function clampWrong(x: SafeInt, lo: Celsius, hi: Celsius): SafeInt {
  requires(lo <= hi);
  ensures((r: SafeInt) => lo <= r && r <= hi);
  if (x < lo) return lo as SafeInt;
  return x; // expect: postcondition
}

export function first(xs: readonly Percent[]): Percent {
  return getChecked(xs, 0 as Nat); // expect: precondition of the called function
}

function getChecked(xs: readonly Percent[], i: Nat): Percent {
  requires(i < xs.length);
  return xs[i];
}

export function narrow(x: Percent): Celsius {
  return x as Celsius; // expect: outside Celsius
}

export const TOO_HOT: readonly Celsius[] = [20 as Celsius, 70 as Celsius]; // expect: outside Celsius

function maybeFirst(xs: readonly Percent[]): Percent | undefined {
  if (xs.length === 0) return undefined;
  return xs[0];
}

export function firstOrIndex(xs: readonly Percent[]): Percent {
  const v = maybeFirst(xs);
  if (v !== undefined) return v;
  return xs[0]; // expect: index may be out of range
}

export function alwaysSome(xs: readonly Percent[]): Percent | undefined {
  ensures((r: Percent | undefined) => r !== undefined);
  return maybeFirst(xs); // expect: postcondition
}

export type Slot = { readonly hour: Int<0, 23>; readonly booked: boolean };

export function later(s: Slot): Slot {
  return { ...s, hour: (s.hour + 1) as Int<0, 23> }; // expect: outside Int<0, 23>
}

export function book(s: Slot): Slot {
  ensures((r: Slot) => r.hour === s.hour + 1);
  return { hour: s.hour, booked: true }; // expect: postcondition
}

export type Shape =
  | { readonly kind: "square"; readonly side: Int<1, 100> }
  | { readonly kind: "rect"; readonly w: Int<1, 100>; readonly h: Int<1, 100> }
  | { readonly kind: "dot" };

export function grow(s: Shape): Shape {
  if (s.kind !== "square") return s;
  return { kind: "square", side: (s.side + 1) as Int<1, 100> }; // expect: outside Int<1, 100>
}

/** `addOne` promises the same `id`, not a bigger one. */
export function nextId(item: Item): Nat {
  ensures((r: Nat) => r === item.id + 1);
  const more = addOne(item);
  return more.id; // expect: postcondition
}

export function thirdIsA(s: string): boolean {
  return s[2] === "a"; // expect: string index may be out of range
}

export function code(s: string): Nat {
  if (s.length === 0) return 0 as Nat;
  return s.charCodeAt(s.length) as Nat; // expect: charCodeAt: index may be out of range
}

export function tail(s: string, from: Nat): string {
  if (!isCharBoundary(s, from)) return s;
  return s.slice(from); // expect: slice(start, end) needs 0 <= start <= end <= length
}

/** Unbounded concatenation could pass the engine's string length limit. */
export function twice(s: string): string {
  return s + s; // expect: may make a string longer than
}

/** Two safe integers can multiply past 2^53. */
export function square(x: SafeInt): SafeInt {
  return (x * x) as SafeInt; // expect: `*` may leave the safe integer range
}

/** 100 * 100 is 10000, one past the range. */
export function tooTight(a: Int<0, 100>, b: Int<0, 100>): Int<0, 9999> {
  return (a * b) as Int<0, 9999>; // expect: outside Int<0, 9999>
}

export function setAt(xs: readonly Nat[], i: Nat, v: Nat): readonly Nat[] {
  const out: Nat[] = [...xs];
  out[i] = v; // expect: index may be out of range (JS would grow the array
  return out;
}

/** Doubling an array of any length can pass 2^32 − 1 elements. */
export function doubled(xs: readonly Nat[]): readonly Nat[] {
  return [...xs, ...xs]; // expect: longer than 2^32 − 1 elements
}

export function middle(xs: readonly Nat[]): readonly Nat[] {
  return xs.slice(1, 3); // expect: slice(start, end) needs 0 <= start <= end <= length
}

/** A sum of any number of elements can overflow: the callback is proved for every accumulator. */
export function total(xs: readonly Nat[]): Nat {
  return xs.reduce((sum: Nat, x) => (sum + x) as Nat, 0 as Nat); // expect: may leave the safe integer range
}

export function bumpAll(xs: readonly Int<0, 9>[]): readonly Int<0, 9>[] {
  return xs.map((x) => (x + 1) as Int<0, 9>); // expect: may be outside
}

export function nextComma(s: string, from: Nat): Nat | undefined {
  return indexOf(s, ",", from); // expect: `from` must be proved 0 <= from <= s.length
}

export function afterSpace(s: string): string {
  const i = indexOf(s, " ");
  const k = i === undefined ? 0 : i + 2;
  if (!isCharBoundary(s, k)) return s;
  return s.slice(k); // expect: slice(start, end) needs 0 <= start <= end <= length
}

export function nextZero(xs: readonly Nat[], from: Nat): Nat | undefined {
  return indexOf(xs, 0 as Nat, from); // expect: `from` must be proved 0 <= from <= xs.length
}

export function afterBig(xs: readonly Nat[]): Nat {
  const i = findIndex(xs, (x) => x > 3);
  return i === undefined ? (0 as Nat) : xs[i + 1]; // expect: index may be out of range
}

export function firstPositive(xs: readonly Nat[]): Nat | undefined {
  ensures((r: Nat | undefined) => r === undefined || xs[r] > 0); // expect: a contract must make sense for every result its type allows
  return findIndex(xs, (x) => x > 0);
}

function positiveAt(xs: readonly Nat[], i: Nat): Nat {
  requires(xs[i] > 0); // expect: a precondition must make sense for every argument
  return xs[i];
}

export function countUp(n: Int<0, 100>): Nat {
  let k = 0;
  for (let i = 0; i < n; i++) {
    invariant(0 <= k && k <= 10); // expect: loop invariant may not be kept: it may hold before an iteration but not after it
    k++;
  }
  return k as Nat;
}

export function startHigh(n: Int<0, 100>): Nat {
  let k = 50;
  for (let i = 0; i < n; i++) {
    invariant(0 <= k && k <= 10); // expect: loop invariant may not hold when the loop starts
  }
  return k as Nat;
}

export function firstUnit(s: string): string {
  return s.length === 0 ? s : s.slice(0, 1); // expect: slice may cut a character in half
}

export function at(s: string, i: Nat): string {
  return i < s.length ? s[i] : ""; // expect: `s[i]` may be half a character
}

/** Half a character can be built on purpose: a lone surrogate. */
export function lone(): string {
  const s = "\u{1F600}";
  return s.slice(1); // expect: slice may cut a character in half
}

export type Row = { readonly qty: Int<0, 100>; readonly price: Int<0, 1_000_000> };

export function shuffled(xs: readonly Nat[]): readonly Nat[] {
  return xs.toSorted(() => 1); // expect: toSorted: the comparator may not be consistent
}

export function badTieBreak(rows: readonly Row[]): readonly Row[] {
  return rows.toSorted((a, b) => (a.qty !== b.qty ? a.qty - b.qty : 1)); // expect: toSorted: the comparator may not be consistent
}

export function threshold(xs: readonly Nat[]): readonly Nat[] {
  return xs.toSorted((a, b) => (a < 5 ? -1 : 1)); // expect: toSorted: the comparator may not be consistent
}

export function bigDiff(xs: readonly SafeInt[]): readonly SafeInt[] {
  return xs.toSorted((a, b) => a - b); // expect: `-` may leave the safe integer range
}

export type Side = "left" | "right";

export function sideOf(s: string): Side {
  return s as Side; // expect: value may be outside Side ("left" | "right")
}

export type Quarter = 0 | 90 | 180 | 270;

export function quarterOf(n: Int<0, 3>): Quarter {
  return (n * 89) as Quarter; // expect: value may be outside Quarter (0 | 90 | 180 | 270)
}

export function firstOf(xs: readonly Nat[]): Nat {
  const [first] = xs; // expect: index may be out of range
  return first;
}

export function allTags(tags: readonly string[]): string {
  return tags.join(", "); // expect: join may make a string longer than
}

export function emojiFill(s: string, n: Int<0, 100>): string {
  return s.padStart(n, "\u{1F600}"); // expect: padStart may cut the fill in the middle of a character
}

export function hugePad(s: string, n: Nat): string {
  return s.padEnd(n); // expect: padEnd may make a string longer than
}
