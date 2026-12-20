// tsverify runtime library.
//
// Everything here is a no-op at runtime: contracts are read by the verifier
// (`tsverify file.ts`), never executed. Verified code runs as plain TypeScript.

declare const IntRange: unique symbol;

/**
 * An integer in the closed range Lo..Hi (both must be safe integers).
 *
 * To `tsc` this is just `number`: literals, arithmetic results and other
 * `Int` types are all assignable, because `tsc` can't check ranges anyway.
 * The verifier reads `Lo` and `Hi` from the annotation and proves that every
 * value stored into an `Int<Lo, Hi>` really is an integer in range.
 * (The intersection only keeps the alias name visible in editor hovers.)
 */
export type Int<Lo extends number, Hi extends number> = number & {
  readonly [IntRange]?: unknown;
};

/** Any integer JS `number` represents exactly: ±(2^53 − 1). */
export type SafeInt = Int<-9007199254740991, 9007199254740991>;
/** Non-negative safe integer. */
export type Nat = Int<0, 9007199254740991>;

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
