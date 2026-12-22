// Deliberate bugs with spec functions. Each one is marked with an `expect:`
// comment holding part of the error.
import { type Int, type Nat, ensures, invariant, requires, spec } from "tsverify";

type S = Int<0, 1000>;

const sum = spec((xs: readonly S[], n: number): number => {
  requires(0 <= n && n <= xs.length);
  return n === 0 ? 0 : sum(xs, n - 1) + xs[n - 1];
});

/** Skips the first element. */
export function skipsFirst(xs: readonly S[]): Nat {
  ensures((r: Nat) => r === sum(xs, xs.length));
  let t = 0;
  if (xs.length > 1000) return 0 as Nat; // expect: postcondition
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length && 0 <= t && t <= i * 1000);
    invariant(t === sum(xs, i)); // expect: may not be kept
    if (i > 0) t += xs[i];
  }
  return t as Nat;
}

/** Would prove anything: `f(n) === f(n) + 1`. */
const endless = spec((n: number): number => endless(n) + 1); // expect: may never end

const ping = spec((n: number): boolean => !pong(n)); // expect: may never end
const pong = spec((n: number): boolean => ping(n)); // expect: may never end

const last = spec((xs: readonly S[]): number => xs[xs.length - 1]); // expect: index may be out of range

export function outside(xs: readonly S[]): Nat {
  ensures((r: Nat) => r === sum(xs, xs.length + 1)); // expect: precondition
  return 0 as Nat; // expect: postcondition
}
