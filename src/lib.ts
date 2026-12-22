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
 * The intended ways to get one:
 * - in `*.verified.ts` files, `expr as Percent` is a proof obligation, so
 *   constants live there too: `export const PASS = 60 as Percent`;
 * - from outside, `Percent.from(x)`, which gives `Percent | undefined`; `tsc`
 *   makes the caller handle `undefined`.
 * Unverified code can still forge one (a cast, `any`); the optional
 * `tsverify/eslint` rules catch the common ways.
 *
 * The `"Int"` member keeps casts between ranges legal for `tsc` (verified code
 * proves them); `Lo | Hi` keeps assignment between ranges illegal.
 */
export type Int<Lo extends number, Hi extends number> = number & {
  readonly [IntBrand]: Lo | Hi | "Int";
};

// ---- runtime checkers -------------------------------------------------------
//
// Doors into verified types for values only known at runtime (an API
// response, `JSON.parse` output, storage). `from` never throws: anything
// unexpected, including a getter, a Proxy trap that throws or an inherited
// field, gives `undefined`. What it returns is a fresh copy made of plain
// objects and arrays, so verified code only ever sees plain data.

const FAIL: unique symbol = Symbol("tsverify.fail");
type Fail = typeof FAIL;
const PARSE: unique symbol = Symbol("tsverify.parse");

/** Checks an unknown value against a type `T`. */
export interface Checker<T> {
  /**
   * `x` as a `T` (a fresh plain copy for records and arrays), or `undefined`
   * if it is not one. Never throws. (For `optional(c)`, a valid `undefined`
   * and a failure look the same: check fields of records instead.)
   */
  from(x: unknown): T | undefined;
  /** @internal */
  readonly [PARSE]: (x: unknown) => T | Fail;
}

/** The type a checker checks: `CheckedType<typeof Item>`. */
export type CheckedType<C> = C extends Checker<infer T> ? T : never;

function checker<T>(parse: (x: unknown) => T | Fail): Checker<T> {
  return {
    [PARSE]: parse,
    from(x: unknown): T | undefined {
      try {
        const v = parse(x);
        return v === FAIL ? undefined : v;
      } catch {
        return undefined; // a Proxy trap or similar threw
      }
    },
  };
}

/** An own data property of `x`: never runs a getter, never reads the prototype chain. */
function own(x: object, key: string | number): unknown | Fail {
  const d = Object.getOwnPropertyDescriptor(x, key);
  if (d === undefined) return undefined;
  return "value" in d ? (d.value as unknown) : FAIL;
}

/** A `string`. */
export const Str: Checker<string> = checker((x) => (typeof x === "string" ? x : FAIL));
/** A `boolean`. */
export const Bool: Checker<boolean> = checker((x) => (typeof x === "boolean" ? x : FAIL));

/** Exactly the string `value`: a tagged union's tag, `literal("add")`. */
export function literal<const V extends string>(value: V): Checker<V> {
  return checker((x) => (x === value ? value : FAIL));
}

/** `T | undefined`. */
export function optional<T>(c: Checker<T>): Checker<T | undefined> {
  return checker((x) => (x === undefined ? undefined : c[PARSE](x)));
}

/** A real array of `T` without holes, copied: `readonly T[]`. */
export function arrayOf<T>(c: Checker<T>): Checker<readonly T[]> {
  return checker((x) => {
    if (!Array.isArray(x)) return FAIL;
    const n = own(x, "length");
    if (typeof n !== "number") return FAIL;
    const out: T[] = [];
    for (let i = 0; i < n; i++) {
      // A hole fails, so even `new Array(2 ** 32 - 1)` is rejected at once.
      if (!Object.prototype.hasOwnProperty.call(x, i)) return FAIL;
      const raw = own(x, i);
      if (raw === FAIL) return FAIL;
      const v = c[PARSE](raw);
      if (v === FAIL) return FAIL;
      out.push(v);
    }
    return out;
  });
}

/**
 * A record with these fields, copied: extra fields are dropped. Next to its
 * type, `export const Item = record({ id: Nat, qty: Qty })`; `tsc` then
 * rejects a checker whose result doesn't fit `Item` where one is expected.
 */
export function record<F extends Record<string, Checker<unknown>>>(
  fields: F,
): Checker<{ readonly [K in keyof F]: CheckedType<F[K]> }> {
  const keys = Object.keys(fields);
  return checker((x) => {
    if (typeof x !== "object" || x === null || Array.isArray(x)) return FAIL;
    const entries: [string, unknown][] = [];
    for (const k of keys) {
      const raw = own(x, k);
      if (raw === FAIL) return FAIL;
      const v = fields[k]![PARSE](raw);
      if (v === FAIL) return FAIL;
      entries.push([k, v]);
    }
    // fromEntries defines own properties, so even a field named `__proto__` stays a field.
    return Object.fromEntries(entries) as { readonly [K in keyof F]: CheckedType<F[K]> };
  });
}

/** One of these: `union(Move, Resize, Reset)` for `type Event = Move | Resize | Reset`. */
export function union<C extends Checker<unknown>[]>(...variants: C): Checker<CheckedType<C[number]>> {
  return checker((x) => {
    for (const v of variants) {
      const r = v[PARSE](x);
      if (r !== FAIL) return r as CheckedType<C[number]>;
    }
    return FAIL;
  });
}

/** Runtime door into an `Int` type, for values only known at runtime. */
export interface IntRange<Lo extends number, Hi extends number> extends Checker<Int<Lo, Hi>> {
  readonly lo: Lo;
  readonly hi: Hi;
  /** The value as an `Int<Lo, Hi>`, or `undefined` if it is not an integer in range. */
  from(x: unknown): Int<Lo, Hi> | undefined;
  /** Type guard: is `x` an integer in Lo..Hi? */
  is(x: unknown): x is Int<Lo, Hi>;
  /**
   * Decimal text as an `Int<Lo, Hi>`, or `undefined`: an optional `-`, then
   * ASCII digits, nothing else. Unlike `Number(s)`, `""` and `" "` aren't 0,
   * and `" 12 "`, `"+1"`, `"1e2"`, `"0x10"`, `"1_000"` and `"12.0"` are
   * rejected. Never throws.
   */
  parse(s: string): Int<Lo, Hi> | undefined;
}

/**
 * `export const Percent = intRange(0, 100)` next to
 * `export type Percent = Int<0, 100>`, with the same safe integer bounds.
 */
export function intRange<Lo extends number, Hi extends number>(lo: Lo, hi: Hi): IntRange<Lo, Hi> {
  const is = (x: unknown): x is Int<Lo, Hi> => typeof x === "number" && Number.isInteger(x) && lo <= x && x <= hi;
  const parse = (s: string): Int<Lo, Hi> | undefined => {
    if (typeof s !== "string" || !/^-?[0-9]+$/.test(s)) return undefined;
    const n = Number(s) + 0; // + 0 turns "-0" into 0
    // Past 2^53 − 1 the conversion rounds, to 2^53 or more: never a safe integer.
    return Number.isSafeInteger(n) && is(n) ? n : undefined;
  };
  return { lo, hi, is, parse, ...checker((x) => (is(x) ? x : FAIL)) };
}

/** Any integer JS `number` represents exactly: ±(2^53 − 1). */
export type SafeInt = Int<-9007199254740991, 9007199254740991>;
export const SafeInt = intRange(-9007199254740991, 9007199254740991);
/** Non-negative safe integer. */
export type Nat = Int<0, 9007199254740991>;
export const Nat = intRange(0, 9007199254740991);

/**
 * A contract's condition. As `() => condition` it never runs; written plainly,
 * JS evaluates it and ignores the result.
 */
export type Condition = boolean | (() => boolean);

/** Precondition. Must be at the start of a function body. */
export function requires(_condition: Condition): void {}

/**
 * Postcondition. Must be at the start of a function body.
 * The parameter names the function's result: `ensures((r: Nat) => r <= n)`.
 */
export function ensures<R>(_condition: (result: R) => boolean): void {}

/** Termination measure for a loop. Must be at the start of the loop body. */
export function decreases(..._measure: number[]): void {}

/** Loop invariant. Must be at the start of a loop body. */
export function invariant(_condition: Condition): void {}

/** Proof hint: the verifier must prove `condition` holds here. */
export function assert(_condition: Condition): void {}

/** Specification only: `forall((k: number) => ...)`. */
export function forall(_p: (...xs: number[]) => boolean): boolean {
  return true;
}

/** Specification only: `exists((k: number) => ...)`. */
export function exists(_p: (...xs: number[]) => boolean): boolean {
  return true;
}

/** What `spec` returns. The `@deprecated` tag is for unverified code, where the `no-deprecated` lint rule reports calls. */
export interface SpecFunction<A extends unknown[], R> {
  /** @deprecated Only for contracts: JS never computes a spec function, so this gives `undefined`. */
  (...args: A): R;
}

/**
 * Specification only: a function for contracts, which may call itself.
 * `const sum = spec((xs: readonly Nat[], n: number): number => n <= 0 ? 0 : ...)`
 * `number` is any integer. The verifier proves it terminates and rejects calls
 * outside contracts; JS never runs `_f`, so what it returns has no meaning.
 */
export function spec<A extends unknown[], R extends number | boolean>(_f: (...args: A) => R): SpecFunction<A, R> {
  return () => undefined as never;
}

/** Specification only: logical implication `a ==> b`. */
export function implies(a: boolean, b: boolean): boolean {
  return !a || b;
}

/**
 * The first position at or after `from` where `t` occurs in `s`, or `v` in `xs`;
 * `undefined` when there is none (JS's `indexOf` gives -1, which `slice` reads
 * as "from the end"). In verified files `from` is proved `0 <= from <= length`,
 * and arrays hold integers, strings or booleans, which `===` compares by value.
 */
export function indexOf(s: string, t: string, from?: number): Nat | undefined;
export function indexOf<T>(xs: readonly T[], v: NoInfer<T>, from?: number): Nat | undefined;
export function indexOf(s: string | readonly unknown[], t: unknown, from: number = 0): Nat | undefined {
  const i = typeof s === "string" ? s.indexOf(t as string, from) : s.indexOf(t, from);
  return i < 0 ? undefined : (i as Nat);
}

/** The last position where `t` occurs in `s`, or `v` in `xs`, or `undefined` (JS's `lastIndexOf` gives -1). */
export function lastIndexOf(s: string, t: string): Nat | undefined;
export function lastIndexOf<T>(xs: readonly T[], v: NoInfer<T>): Nat | undefined;
export function lastIndexOf(s: string | readonly unknown[], t: unknown): Nat | undefined {
  const i = typeof s === "string" ? s.lastIndexOf(t as string) : s.lastIndexOf(t);
  return i < 0 ? undefined : (i as Nat);
}

/** The first index whose element passes `p`, or `undefined` (JS's `findIndex` gives -1). */
export function findIndex<T>(xs: readonly T[], p: (x: T, i: number) => boolean): Nat | undefined {
  const i = xs.findIndex(p);
  return i < 0 ? undefined : (i as Nat);
}

/**
 * Whether cutting `s` at code unit `k` keeps every character whole: false only
 * between the two halves of a surrogate pair (an emoji or other character past
 * U+FFFF, which UTF-16 stores as two code units). In verified files, `slice`
 * and `s[i]` must be proved not to cut there; check this first where the
 * prover can't see it. Like Rust's `str::is_char_boundary`.
 */
export function isCharBoundary(s: string, k: number): boolean {
  if (!(0 < k && k < s.length)) return true;
  const before = s.charCodeAt(k - 1);
  const at = s.charCodeAt(k);
  return !(before >= 0xd800 && before <= 0xdbff && at >= 0xdc00 && at <= 0xdfff);
}
