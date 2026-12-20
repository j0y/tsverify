// Every function here is proved free of runtime errors: no out-of-range index,
// no integer leaving its declared range, no reachable `throw`. Exported
// functions accept every input their types allow (no `requires`), because
// unverified callers can't be held to one; "no answer" is `undefined`.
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

/** Indexing that accepts every index: out of range means no answer. */
export function get(xs: readonly Percent[], i: Nat): Percent | undefined {
  if (i >= xs.length) return undefined;
  return xs[i];
}

/** Clamping any integer into a narrow range yields that range's type. */
export function clamp(x: SafeInt, lo: Celsius, hi: Celsius): Celsius | undefined {
  ensures((r: Celsius | undefined) => (r === undefined) === (lo > hi));
  ensures((r: Celsius | undefined) => r === undefined || (lo <= r && r <= hi));
  if (lo > hi) return undefined; // an empty range has no answer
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

/**
 * Not exported, so it may require: every call in this file is proved to meet
 * `readings.length > 0`.
 */
function hottestOf(readings: readonly Celsius[]): Celsius {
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

/** Exported, so it accepts every input: an empty list has no hottest reading. */
export function hottest(readings: readonly Celsius[]): Celsius | undefined {
  ensures((r: Celsius | undefined) => (r === undefined) === (readings.length === 0));
  if (readings.length === 0) return undefined;
  const best = hottestOf(readings);
  return best;
}

/** Summing is safe only for a bounded number of items; more has no answer. */
export function total(items: readonly Cents[]): Int<-10_000_000_000_000, 10_000_000_000_000> | undefined {
  if (items.length > 1000) return undefined;
  let sum = 0;
  for (let i = 0; i < items.length; i++) {
    invariant(0 <= i && i <= items.length);
    invariant(-10_000_000_000 * i <= sum && sum <= 10_000_000_000 * i);
    sum += items[i];
  }
  return sum as Int<-10_000_000_000_000, 10_000_000_000_000>;
}

/** Results of other functions flow through; `??` supplies a default. */
export function lastOr(xs: readonly Percent[], fallback: Percent): Percent {
  if (xs.length === 0) return fallback;
  const last = get(xs, (xs.length - 1) as Nat);
  return last ?? fallback;
}

/** Multiplying two variables: their `Int` ranges bound the product, signs included. */
export function area(w: Int<-50, 30>, h: Int<-7, 20>): Int<-1000, 600> {
  return (w * h) as Int<-1000, 600>;
}

/** A wide value is narrowed first, so its range can bound the product. */
export function scaled(x: SafeInt, factor: Int<0, 1000>): SafeInt | undefined {
  if (x < -1_000_000_000 || x > 1_000_000_000) return undefined;
  const small = x as Int<-1_000_000_000, 1_000_000_000>;
  return (small * factor) as SafeInt;
}

/** `*=` on a plain variable: the other factor's range bounds the product. */
export function withTax(base: Int<0, 1000>, rate: Int<1, 3>): Int<0, 3000> {
  let total = 0;
  total += base;
  total *= rate;
  return total as Int<0, 3000>;
}

/** A factor with no declared range (a loop counter), bounded by its invariant. */
export function triangle(step: Int<0, 1000>, n: Int<0, 100>): Int<0, 100_000> {
  let last = 0;
  for (let i = 0; i <= n; i++) {
    invariant(0 <= i && i <= n + 1);
    invariant(0 <= last && last <= 1000 * n);
    last = i * step;
  }
  return last as Int<0, 100_000>;
}
