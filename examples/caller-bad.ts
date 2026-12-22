// Unverified code the tsverify/eslint rules must reject. Each bad line is marked
// with an `expect:` comment naming the rule that reports it.
import { avg, Celsius, PASSING, type Percent, SAMPLE_SCORES } from "./ok.verified.ts";
import { sum } from "./specs.verified.ts";

const n = Number(process.argv.at(2));
const ns: readonly number[] = [n];

export const a = avg(1.823472 as Percent, PASSING); // expect: no-unsafe-type-assertion
export const b = avg(n as Percent, PASSING); // expect: no-unsafe-type-assertion
export const c = avg("x" as unknown as Percent, PASSING); // expect: no-unsafe-type-assertion
export const d = ns as readonly Percent[]; // expect: no-unsafe-type-assertion
export const e = avg(n as never, PASSING); // expect: no-unsafe-type-assertion
export const f = avg(JSON.parse("42"), PASSING); // expect: no-unsafe-argument
export const g: Percent = JSON.parse("42"); // expect: no-unsafe-assignment
export const h = Celsius.from(n)!; // expect: no-non-null-assertion
export const i = SAMPLE_SCORES[5]; // expect: no-restricted-syntax
export const [j] = SAMPLE_SCORES; // expect: no-restricted-syntax
export const l = sum([], 0); // expect: no-deprecated

export function load<T>(key: string): T { // expect: no-unnecessary-type-parameters
  return JSON.parse(key); // expect: no-unsafe-return
}

// @ts-ignore // expect: ban-ts-comment
export const k: Percent = 1.5;
