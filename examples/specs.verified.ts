// Spec functions: recursive definitions that exist only in contracts, to say
// what a loop computes. JS never runs them.
import { type Int, type Nat, assert, ensures, forall, implies, invariant, requires, spec } from "tsverify";

export type Points = Int<0, 1000>;
export type Total = Int<0, 1_000_000>;
export type Task = { readonly done: boolean; readonly points: Points };

/** The sum of the first `n` elements. `number` in a spec function is any integer. */
export const sum = spec((xs: readonly Points[], n: number): number => {
  requires(0 <= n && n <= xs.length);
  return n === 0 ? 0 : sum(xs, n - 1) + xs[n - 1];
});

export function total(xs: readonly Points[]): Total | undefined {
  ensures((r: Total | undefined) => r === undefined || r === sum(xs, xs.length));
  if (xs.length > 1000) return undefined;
  let t: Total = 0 as Total;
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length && t <= i * 1000);
    invariant(t === sum(xs, i));
    t = (t + xs[i]) as Total;
  }
  return t;
}

/** Counting, with a contract the spec function proves by induction. */
const doneCount = spec((ts: readonly Task[], n: number): number => {
  requires(0 <= n && n <= ts.length);
  ensures((r: number) => 0 <= r && r <= n);
  if (n === 0) return 0;
  const before = doneCount(ts, n - 1);
  return ts[n - 1].done ? before + 1 : before;
});

export function countDone(ts: readonly Task[]): Nat {
  ensures((r: Nat) => r === doneCount(ts, ts.length));
  let n = 0;
  for (const [i, t] of ts.entries()) {
    invariant(n === doneCount(ts, i));
    if (t.done) n++;
  }
  return n as Nat;
}

const noneDone = spec((ts: readonly Task[], n: number): boolean => forall((k) => implies(0 <= k && k < n && k < ts.length, !ts[k].done)));

export function firstDone(ts: readonly Task[]): Nat | undefined {
  ensures((r: Nat | undefined) => r === undefined ? noneDone(ts, ts.length) : noneDone(ts, r));
  for (let i = 0; i < ts.length; i++) {
    invariant(0 <= i && i <= ts.length && noneDone(ts, i));
    // `implies` evaluates `ts[i - 1].done` in JS even when `i` is 0: an arrow function never runs.
    invariant(() => implies(i > 0, !ts[i - 1].done));
    if (ts[i].done) return i as Nat;
  }
  return undefined;
}

/** A lemma, proved by a loop: `push`ing `v` adds `v` to the sum. */
function pushAdds(xs: readonly Points[], v: Points): boolean {
  requires(xs.length < 1000);
  ensures(() => sum([...xs, v], xs.length + 1) === sum(xs, xs.length) + v);
  for (let i = 0; i < xs.length; i++) {
    invariant(0 <= i && i <= xs.length);
    invariant(sum([...xs, v], i) === sum(xs, i));
  }
  return true;
}

/** Splits a bill so that no cent is lost: the shares add up to it exactly. */
export function splitBill(bill: Points, people: Int<1, 100>): readonly Points[] {
  ensures((r: readonly Points[]) => r.length === people && sum(r, r.length) === bill);
  const base = Math.floor(bill / people);
  const extra = bill % people;
  const out: Points[] = [];
  for (let i = 0; i < people; i++) {
    invariant(0 <= i && i <= people && out.length === i);
    invariant(sum(out, out.length) === i * base + Math.min(i, extra));
    const share = (i < extra ? base + 1 : base) as Points;
    pushAdds(out, share);
    out.push(share);
  }
  assert(people * base + extra === bill);
  return out;
}
