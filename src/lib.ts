// tsverify runtime library.
//
// Contracts are no-ops at runtime: they are read by the verifier
// (`tsverify file.ts`), never executed. Verified code runs as plain TypeScript.
// Nothing in this library throws.

declare const IntBrand: unique symbol;

/**
 * An integer in the closed range Lo..Hi (both must be safe integer literals).
 *
 * The brand is required, so `tsc` rejects a plain `number`, a float, a bare
 * literal or an `Int` of another range where an `Int<Lo, Hi>` is expected.
 * Every way in is checked before the program runs, or forced into a branch:
 * - verified code: `expr as Percent` is a proof obligation (`tsverify file.ts`);
 * - other code: `85 as Percent` is checked by the lint (`tsverify` on unmarked files), which rejects
 *   any cast it can't check;
 * - runtime data: `Percent.from(x)` gives `Percent | undefined`, and `tsc`
 *   makes the caller handle `undefined`.
 *
 * The `"Int"` member keeps casts between ranges legal for `tsc` (the verifier
 * or the linter checks them); `Lo | Hi` keeps assignment between ranges illegal.
 */
export type Int<Lo extends number, Hi extends number> = number & {
  readonly [IntBrand]: Lo | Hi | "Int";
};

/** Runtime door into an `Int` type, for values only known at runtime. */
export interface IntRange<Lo extends number, Hi extends number> {
  readonly lo: Lo;
  readonly hi: Hi;
  /** The value as an `Int<Lo, Hi>`, or `undefined` if it is not an integer in range. */
  from(x: unknown): Int<Lo, Hi> | undefined;
  /** Type guard: is `x` an integer in Lo..Hi? */
  is(x: unknown): x is Int<Lo, Hi>;
}

/**
 * `export const Percent = intRange(0, 100)` next to
 * `export type Percent = Int<0, 100>`. Bounds must be safe integer literals
 * with lo <= hi (checked by the lint).
 */
export function intRange<Lo extends number, Hi extends number>(lo: Lo, hi: Hi): IntRange<Lo, Hi> {
  const is = (x: unknown): x is Int<Lo, Hi> => typeof x === "number" && Number.isInteger(x) && lo <= x && x <= hi;
  return { lo, hi, is, from: (x) => (is(x) ? x : undefined) };
}

/** Any integer JS `number` represents exactly: ±(2^53 − 1). */
export type SafeInt = Int<-9007199254740991, 9007199254740991>;
export const SafeInt = intRange(-9007199254740991, 9007199254740991);
/** Non-negative safe integer. */
export type Nat = Int<0, 9007199254740991>;
export const Nat = intRange(0, 9007199254740991);

/** Precondition. Must be at the start of a function body. */
export function requires(_condition: boolean): void {}

/**
 * Postcondition. Must be at the start of a function body.
 * The parameter names the function's result: `ensures((r: Nat) => r <= n)`.
 */
export function ensures<R>(_condition: (result: R) => boolean): void {}

/** Termination measure, for a recursive function or a loop. */
export function decreases(..._measure: number[]): void {}

/** Loop invariant. Must be at the start of a loop body. */
export function invariant(_condition: boolean): void {}

/** Proof hint: the verifier must prove `condition` holds here. */
export function assert(_condition: boolean): void {}

/** Specification only: `forall((k: number) => ...)`. */
export function forall(_p: (...xs: number[]) => boolean): boolean {
  return true;
}

/** Specification only: `exists((k: number) => ...)`. */
export function exists(_p: (...xs: number[]) => boolean): boolean {
  return true;
}

/** Specification only: logical implication `a ==> b`. */
export function implies(a: boolean, b: boolean): boolean {
  return !a || b;
}
