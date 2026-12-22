// Uses of spec functions, and of contracts, that are outside the subset.
import { type Int, type Nat, assert, exists, forall, implies, invariant, requires, spec } from "tsverify";

type S = Int<0, 1000>;
type Item = { readonly ok: boolean; readonly tags: readonly string[] };

const twice = spec((n: number): number => 2 * n);

/** JS never computes a spec function. */
export function run(a: S): boolean {
  const t = twice(a); // expect: only exists in contracts
  return t === 0;
}

export function passed(): number { // expect: plain `number`
  return 0;
}

export function named(a: S): boolean {
  const f = twice === twice; // expect: only supported on
  return f;
}

const untyped = spec((n: number) => n + 1); // expect: explicit return type
const items = spec((xs: readonly number[]): number => 0); // expect: plain `number`
const a1 = spec((n: number): number => n), a2 = 1; // expect: one spec function at a time

function loops(n: S): Nat {
  let k = 0;
  while (k < n) k++;
  return k as Nat;
}
const usesLoop = spec((n: S): number => loops(n)); // expect: can't be used in a contract

function isOk(x: Item): boolean {
  return x.ok;
}

/** JS evaluates `xs[i - 1].ok` even when `i > 0` is false, and throws. */
export function evaluated(xs: readonly Item[]): boolean {
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length);
    invariant(implies(i > 0, xs[i - 1].ok)); // expect: evaluates `b` even when `a` is false
    if (!xs[i].ok) return false;
  }
  return true;
}

export function evaluatedCall(xs: readonly Item[]): boolean {
  assert(implies(xs.length > 0, isOk(xs[0]))); // expect: may throw when JS evaluates
  return true;
}

export function evaluatedSpec(xs: readonly Item[]): boolean {
  assert(twice(xs.length) < 1 || xs[0].tags.length > 0); // expect: `twice(...)` isn't computed there
  return true;
}

export function evaluatedExists(xs: readonly Item[]): boolean {
  assert(!exists((k) => 0 <= k && k < xs.length) || xs[0].ok); // expect: `exists(...)` isn't computed there
  return true;
}

/** Fine: `forall` never calls its argument, and an arrow function never runs. */
export function notEvaluated(xs: readonly Item[]): boolean {
  assert(forall((k) => implies(0 <= k && k < xs.length, xs[k].ok || !xs[k].ok)));
  assert(() => implies(xs.length > 0, xs[0].ok || !xs[0].ok));
  return true;
}

function first(xs: readonly Item[]): boolean {
  requires(implies(xs.length > 0, xs[0].ok)); // expect: may throw when JS evaluates
  return true;
}
