// Every function here is proved free of runtime errors: no out-of-range index,
// no integer leaving its declared range, no reachable `throw`.
import {
  type Int,
  type Nat,
  type SafeInt,
  ensures,
  forall,
  implies,
  intRange,
  invariant,
  requires,
} from "tsverify";

export type Percent = Int<0, 100>;
/** For unverified callers: `Percent.from(x)` is `Percent | undefined`. */
export const Percent = intRange(0, 100);
/** Money, in cents: at most ±$100M. */
export type Cents = Int<-10_000_000_000, 10_000_000_000>;
/** A temperature anywhere on Earth, in °C. */
export type Celsius = Int<-90, 60>;
export const Celsius = intRange(-90, 60);

/** Constants are proved here, so unverified code never needs a cast. */
export const PASSING = 60 as Percent;
export const FULL = 100 as Percent;
export const SAMPLE_SCORES: readonly Percent[] = [10 as Percent, 20 as Percent, 30 as Percent];
export const FREEZING = 0 as Celsius;

/** Average of two percentages, rounded down. */
export function avg(a: Percent, b: Percent): Percent {
  return Math.floor((a + b) / 2) as Percent;
}

/** Safe indexing: the caller must prove `i` is in range. */
export function get(xs: readonly Percent[], i: Nat): Percent {
  requires(i < xs.length);
  return xs[i];
}

/** Clamping any integer into a narrow range yields that range's type. */
export function clamp(x: SafeInt, lo: Celsius, hi: Celsius): Celsius {
  requires(lo <= hi);
  ensures((r: Celsius) => lo <= r && r <= hi);
  if (x < lo) return lo;
  if (x > hi) return hi;
  return x as Celsius; // a cast is a proof obligation: proved by the two ifs
}

/**
 * As in SPARK, a `throw` is allowed when it is proved unreachable. Here the
 * parameter's range alone proves it: `people` can never be 0.
 */
export function splitEvenly(total: Cents, people: Int<1, 1000>): Cents {
  if (people === 0) throw new RangeError("nobody to split between");
  return Math.floor(total / people) as Cents;
}

export function hottest(readings: readonly Celsius[]): Celsius {
  requires(readings.length > 0);
  ensures((r: Celsius) =>
    forall((k: number) => implies(0 <= k && k < readings.length, readings[k] <= r)),
  );
  let best: Celsius = readings[0];
  for (let i = 1; i < readings.length; i++) {
    invariant(1 <= i && i <= readings.length);
    invariant(forall((k: number) => implies(0 <= k && k < i, readings[k] <= best)));
    if (readings[i] > best) best = readings[i];
  }
  return best;
}

/** Summing is safe only for a bounded number of items. */
export function total(items: readonly Cents[]): Int<-10_000_000_000_000, 10_000_000_000_000> {
  requires(items.length <= 1000);
  let sum = 0;
  for (let i = 0; i < items.length; i++) {
    invariant(0 <= i && i <= items.length);
    invariant(-10_000_000_000 * i <= sum && sum <= 10_000_000_000 * i);
    sum += items[i];
  }
  return sum as Int<-10_000_000_000_000, 10_000_000_000_000>;
}

/** Calls are checked against the callee's contract. */
export function lastPercent(xs: readonly Percent[]): Percent {
  requires(xs.length > 0);
  return get(xs, (xs.length - 1) as Nat);
}
