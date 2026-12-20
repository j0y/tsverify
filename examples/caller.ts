// Unverified code calling verified code (examples/ok.verified.ts). It passes the
// tsverify/eslint rules: no casts, no `any`, no `!`, no unchecked indexing.
// Every Int comes from a proved constant, a verified function, or `from`.
import { type Int, Nat } from "tsverify";
import { Cart, cartTotal } from "./records.verified.ts";
import { Action, Counter, reduce } from "./unions.verified.ts";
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

// Whole records and unions come in through their checkers: `from` gives a
// fresh plain copy or `undefined`, and never throws.
export function totalOf(data: unknown): Int<0, 1_000_000_000> | "invalid" | "too big" {
  const cart = Cart.from(data);
  if (cart === undefined) return "invalid";
  return cartTotal(cart) ?? "too big";
}

export function step(state: unknown, action: unknown): Counter | undefined {
  const s = Counter.from(state);
  const a = Action.from(action);
  if (s === undefined || a === undefined) return undefined;
  return reduce(s, a);
}
