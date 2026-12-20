// Unverified code calling verified code (examples/ok.ts). `tsverify --lint`
// must accept every cast here: each one is checkable before the program runs.
import { type Int, type Nat } from "tsverify";
import { avg, type Celsius, Celsius as CelsiusRange, get, hottest, type Percent, Percent as PercentRange } from "./ok.ts";

const LIMIT = 60;

export const half = avg(99 as Percent, 100 as Percent); // constants in range
export const warmest = hottest([-90 as Celsius, LIMIT as Celsius, (20 + 5) as Celsius]);
export const scores = [10, 20, 30] as Percent[]; // array literal of constants
export const wide = half as Int<0, 1000>; // narrower Int into a wider one
export const pair = avg(...([50, 60] as [Percent, Percent])); // tuple literal of constants

/** Runtime data goes through `from`; tsc makes the caller handle `undefined`. */
export function parsePercent(input: string): Percent | undefined {
  return PercentRange.from(Number(input));
}

export function averageOf(a: string, b: string): Percent | "invalid" {
  const pa = PercentRange.from(Number(a));
  const pb = PercentRange.from(Number(b));
  if (pa === undefined || pb === undefined) return "invalid";
  return avg(pa, pb);
}

export function firstWarm(xs: readonly number[]): Celsius | undefined {
  const c = xs.filter((x) => CelsiusRange.is(x));
  return c.length > 0 ? hottest(c) : undefined;
}

export const second = get(scores, 1 as Nat);
