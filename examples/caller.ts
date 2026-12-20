// Unverified code calling verified code (examples/ok.verified.ts). It passes the
// tsverify/eslint rules: no casts, no `any`, no `!`, no unchecked indexing.
// Every Int comes from a proved constant, a verified function, or `from`.
import { Nat } from "tsverify";
import {
  avg,
  Celsius,
  FREEZING,
  FULL,
  get,
  hottest,
  PASSING,
  Percent,
  SAMPLE_SCORES,
} from "./ok.verified.ts";

export const half = avg(PASSING, FULL); // proved constants
export const warmest = hottest([FREEZING]);

/** Runtime data goes through `from`; tsc makes the caller handle `undefined`. */
export function parsePercent(input: string): Percent | undefined {
  return Percent.from(Number(input));
}

export function averageOf(a: string, b: string): Percent | "invalid" {
  const pa = Percent.from(Number(a));
  const pb = Percent.from(Number(b));
  if (pa === undefined || pb === undefined) return "invalid";
  return avg(pa, pb);
}

export function warmestOf(xs: readonly number[]): Celsius | undefined {
  return hottest(xs.filter((x) => Celsius.is(x))); // undefined for no valid readings
}

export function scoreAt(i: number): Percent | undefined {
  const n = Nat.from(i);
  return n === undefined ? undefined : get(SAMPLE_SCORES, n); // get accepts any Nat
}

export const first = SAMPLE_SCORES.at(0); // Percent | undefined
