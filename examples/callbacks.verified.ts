// Callbacks: `map`, `filter`, `some`, `every`, `find`, `reduce` with a start
// value, and `includes`. A callback is an arrow function written right here
// with one expression as its body; it is proved for each element, knowing
// which element it is. There is no `findIndex` or `indexOf`: they return -1
// when nothing matches. Use `find` (`undefined`) or `includes`.
import { type Int, type Nat, ensures, forall, implies, invariant } from "tsverify";

export type Cents = Int<0, 1_000_000>;
export type Line = { readonly sku: string; readonly qty: Int<0, 100>; readonly price: Cents };

/** map: one value per element. */
export function prices(lines: readonly Line[]): readonly Cents[] {
  ensures((r: readonly Cents[]) => r.length === lines.length);
  return lines.map((l) => l.price);
}

/** map with arithmetic: proved for every element, using its type's range. */
export function subtotals(lines: readonly Line[]): readonly Int<0, 100_000_000>[] {
  return lines.map((l) => (l.qty * l.price) as Int<0, 100_000_000>);
}

/** filter: the contract knows what the callback kept. */
export function ordered(lines: readonly Line[]): readonly Line[] {
  ensures((r: readonly Line[]) => r.length <= lines.length);
  ensures((r: readonly Line[]) => forall((k: number) => implies(0 <= k && k < r.length, r[k].qty > 0)));
  return lines.filter((l) => l.qty > 0);
}

/** some / every. */
export function anyFree(lines: readonly Line[]): boolean {
  return lines.some((l) => l.price === 0);
}

export function allSmall(lines: readonly Line[], limit: Cents): boolean {
  return lines.every((l) => l.price <= limit);
}

/** find: `Line | undefined`, never -1. */
export function bySku(lines: readonly Line[], sku: string): Line | undefined {
  ensures((r: Line | undefined) => r === undefined || r.sku === sku);
  return lines.find((l) => l.sku === sku);
}

/** reduce: the callback is proved for every accumulator of its type, so the sum is capped. */
export function itemCount(lines: readonly Line[]): Int<0, 10_000> {
  return lines.reduce((n: Int<0, 10_000>, l) => Math.min(n + l.qty, 10_000) as Int<0, 10_000>, 0 as Int<0, 10_000>);
}

/** The index parameter, and a callback reading a captured variable. */
export function shifted(xs: readonly Int<0, 9>[], by: Int<0, 9>): readonly Int<0, 18>[] {
  ensures((r: readonly Int<0, 18>[]) => r.length === xs.length);
  return xs.map((x, i) => (i % 2 === 0 ? x + by : x) as Int<0, 18>);
}

/** includes, on primitives. */
export function isReserved(name: string): boolean {
  const reserved: readonly string[] = ["admin", "root"];
  return reserved.includes(name);
}

/** Callbacks inside loops and contracts, and on a local array. */
export function cheapest(lines: readonly Line[]): Cents | undefined {
  ensures((r: Cents | undefined) => r === undefined || lines.some((l) => l.price === r));
  let best: Cents | undefined = undefined;
  for (let i = 0; i < lines.length; i++) {
    invariant(0 <= i && i <= lines.length);
    invariant(best === undefined || lines.some((l) => l.price === best));
    const p = lines[i].price;
    if (best === undefined || p < best) best = p;
  }
  return best;
}

export function skus(lines: readonly Line[]): readonly string[] {
  const out: string[] = [];
  for (let i = 0; i < lines.length; i++) {
    invariant(0 <= i && i <= lines.length);
    invariant(out.length === i);
    out.push(lines[i].sku);
  }
  return out.filter((s) => s.length > 0);
}

/** Nested callbacks. */
export function hasDuplicate(xs: readonly Nat[]): boolean {
  return xs.some((x, i) => xs.some((y, j) => i !== j && x === y));
}

/** Facts from `every` carry over: the cast below is proved. */
export function firstIfAllNatural(xs: readonly Int<-100, 100>[]): Nat | undefined {
  if (xs.length === 0 || !xs.every((x) => x >= 0)) return undefined;
  return xs[0] as Nat;
}

/** `(x) => x !== undefined` narrows: the result is `Nat[]`, each element proved present. */
export function present(xs: readonly (Nat | undefined)[]): readonly Nat[] {
  ensures((r: readonly Nat[]) => r.length <= xs.length);
  return xs.filter((x) => x !== undefined);
}

/** On `(T | undefined)[]`, `find` returns `undefined` for "no match" and for a matching `undefined` alike. */
export function firstMissingOrBig(xs: readonly (Nat | undefined)[]): Nat | undefined {
  return xs.find((x) => x === undefined || x > 3);
}
