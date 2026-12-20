// Unverified code with casts `tsverify --lint` must reject. Each bad line is
// marked with an `expect:` comment holding part of the error.
import { type Int, intRange } from "tsverify";
import { avg, type Celsius, Celsius as CelsiusRange, type Percent } from "./ok.ts";

const n: number = Number(process.argv[2]);
const ns: number[] = [n];
const c = CelsiusRange.from(n) ?? (0 as Celsius);

export const a = avg(1.823472 as Percent, 50 as Percent); // expect: not an integer
export const b = avg(150 as Percent, 50 as Percent); // expect: 150 is outside Percent
export const d = avg(n as Percent, 50 as Percent); // expect: it is not a constant
export const e = avg("x" as unknown as Percent, 50 as Percent); // expect: can't check this cast
export const f = avg(c as Percent, 50 as Percent); // expect: its type allows -90..60
export const g = [1, 200] as Percent[]; // expect: element 200: 200 is outside
export const h = ns as Percent[]; // expect: cast each element of an array literal
export const h2 = avg(...([50, 160] as [Percent, Percent])); // expect: element 160: 160 is outside
export const i = avg(JSON.parse("42"), 50 as Percent); // expect: an `any` value is used as Percent
export const j = JSON.parse("42") as Percent; // expect: cast of an `any` value
export type Loose = Int<number, number>; // expect: bounds must be integer literals
export const k = intRange(0, 1.5); // expect: bounds must be safe integers
export const l = intRange(10, 0); // expect: empty range

// TypeScript's unsound spots: each yields an Int that nothing checked.
declare const fake: Percent; // expect: a `declare`d value claims to be Percent
function cast<T>(x: unknown): T {
  return x as T;
}
export const m = avg(cast<Percent>(1.5), 50 as Percent); // expect: `T` only appears in the result
export const o = avg(n as never, 50 as Percent); // expect: a cast to `never`
function isPercent(x: unknown): x is Percent { // expect: a user type guard can claim
  return typeof x === "number";
}
export const q = isPercent(n) ? n : fake;
function mk(): Percent; // expect: an overload signature claims to return Percent
function mk(): number {
  return 1.5;
}
export const r = mk();
const xs: Percent[] = [];
const ys: number[] = xs; // expect: a mutable Percent[] used as number[]
ys.push(1.5);
export const s = xs[0]; // expect: indexing an Int array may read `undefined`
export const t = CelsiusRange.from(n)!; // expect: `!` claims this Int is not undefined
// @ts-ignore // expect: @ts-ignore can hide a type error
export const u: Percent = 1.5;
