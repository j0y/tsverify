# tsverify

Proves that code written in a subset of TypeScript cannot fail at runtime,
SPARK-style. Contracts are plain function calls, so `tsc`, editors and
bundlers work unchanged. Dafny is used only as the prover: the TS file runs
as written.

## The guarantee

> **Code in a `*.verified.ts` file cannot fail at runtime, as long as every
> call into it passes values that match the parameter types.**

"Cannot fail" means: no out-of-range index, no integer outside its declared
`Int<Lo, Hi>` range, no arithmetic leaving ±(2^53 − 1), no fractional or
by-zero division, no string longer than every engine allows, no reachable
`throw`, no infinite loop, and every `ensures` holds.

Not covered: memory and time. Lengths are proved under the engine limits, but a
process or browser tab runs out of memory far below those, and a loop is
proved to end, not to end quickly. Bound sizes that come from outside, with
the input's types or a check, where that matters.

Like SPARK, tsverify proves the verified code, not the code around it.
Calls between verified functions, in one file or across verified files,
are proved to meet the contract. Calls from unverified code are the caller's responsibility, and
tsverify makes no claim about that code: TypeScript is unsound by design
(casts, `any`, unchecked indexing, …), and no set of rules makes it sound.
What tsverify does is keep that boundary small and explicit:

- **Typed inputs.** `Int<Lo, Hi>` is a strict brand: `tsc` rejects a plain
  `number`, a float, a bare literal or an `Int` of another range. Values from
  outside go through `Percent.from(x)`, which returns `Percent | undefined`
  (it never throws), and `tsc` makes the caller handle `undefined`. Whole
  records and unions have checkers too: `Item.from(data)`, below.
- **Constants in verified files.** `export const PASSING = 60 as Percent` is
  proved, so other files never need to write a cast.
- **No hidden preconditions.** Exported functions may not use `requires`:
  unverified callers can't be held to one. They accept every value their
  types allow and return `T | undefined` when there is no answer, which `tsc`
  makes the caller handle. Functions that aren't exported keep `requires`,
  proved at every call in the file.
- **Optional lint rules** for unverified code, which catch the common ways to
  break the contract by accident: [docs/lint.md](docs/lint.md).

## Use it in a project

```sh
npm install -D github:j0y/tsverify      # pin with #<tag or commit>
npx tsverify                                # prove every *.verified.ts file
npx tsverify src/grades.verified.ts         # or just these, and the verified files they import
```

The project's `*.verified.ts` files come from the `tsconfig.json` found from
the current directory, and the projects it references (Vite's root tsconfig
lists none itself and references `tsconfig.app.json`). They must stay inside the subset; anything outside it
is an error, never silently skipped.

The project can use any TypeScript version: tsverify brings its own 5.9. The
optional ESLint rules need one below 6.1; with TypeScript 7, use oxlint.

npm builds `dist/` on install (the `prepare` script). Verified code imports
`tsverify` at runtime; everything it exports is a no-op or a non-throwing
check, and its types ship as `.d.ts`.

Dafny is found in this order:
1. `$DAFNY`, if set;
2. `dafny` on PATH;
3. through mise: `mise exec github:dafny-lang/dafny@4.11.0`, which
   downloads the tested Dafny version on first use. With mise installed
   there is nothing to set up.

## Example

```ts
// grades.verified.ts: proved
import { type Int, intRange, requires } from "tsverify";
export type Percent = Int<0, 100>;
export const Percent = intRange(0, 100);   // Percent.from / Percent.is
export const PASSING = 60 as Percent;      // proved

export function avg(a: Percent, b: Percent): Percent {
  return Math.floor((a + b) / 2) as Percent;   // the cast is proved, not trusted
}

function bestOf(xs: readonly Percent[]): Percent {     // not exported: may require
  requires(xs.length > 0);                             // proved at every call below
  let best: Percent = xs[0];
  for (let i = 1; i < xs.length; i++) if (xs[i] > best) best = xs[i];
  return best;
}

export function best(xs: readonly Percent[]): Percent | undefined {   // exported: total
  if (xs.length === 0) return undefined;
  const b = bestOf(xs);
  return b;
}
```

```ts
// app.ts: not proved; keeps the contract by using the types
import { avg, PASSING, Percent } from "./grades.verified.ts";

export function averageWith(input: string): Percent | "invalid" {
  const p = Percent.parse(input);          // Percent | undefined, never throws
  if (p === undefined) return "invalid";   // tsc makes you handle it
  return avg(p, PASSING);
}
```

`Percent.parse(s)` reads an optional `-` and ASCII digits, nothing else.
Don't use `Number(s)` for text: `Number("")` and `Number(" ")` are 0, and
`" 12 "`, `"1e2"` and `"0x10"` are numbers to it too.

`avg(1.5, 50)` or `avg(n, 50)` with a plain `number` fails `tsc`.
`avg(150 as Percent, …)` compiles, but breaks the contract; the lint rules
catch it.

Each range is its own type: `tsc` rejects a `Cents` (`Int<0, 1_000_000>`)
where an `Int<0, 4_950_000_000>` is expected, even though it fits, because
TypeScript can't compare ranges. Widen with a cast in verified code, where
it is proved: `money(price as Int<0, 4_950_000_000>)`.

## Runtime checkers

Data from outside (an API response, `JSON.parse` output, storage) enters
verified types through checkers, declared next to the types:

```ts
import { arrayOf, Bool, literal, Nat, optional, record, Str, union } from "tsverify";

export type Item = { readonly id: Nat; readonly qty: Qty; readonly price: Cents };
export const Item = record({ id: Nat, qty: Qty, price: Cents });
export const Cart = record({ items: arrayOf(Item), coupon: optional(intRange(0, 100)), locked: Bool });
export const Event = union(Move, Resize, Reset);   // each a record with a literal("...") tag
```

```ts
// app.ts: unverified
const cart = Cart.from(await response.json());   // Cart | undefined
if (cart === undefined) return showError();
cartTotal(cart);                                 // a verified function
```

`from(x)` never throws, and returns `undefined` for anything that isn't
exactly the type: a missing or wrongly typed field, a float or out-of-range
Int, an array with holes, an array-like that isn't an array. It reads only
own data properties, so it never runs a getter and ignores fields inherited
from a (possibly polluted) prototype; a Proxy trap that throws gives
`undefined`. What it returns is a fresh copy of plain objects and arrays
(extra fields dropped), so data that came through a checker is plain data,
which is what verified code assumes.

A checker's type is inferred from it, and `tsc` checks that against the type
it is used as: a checker that misses a field, or has a field of the wrong
range, doesn't compile where an `Item` is expected. Checkers don't parse
JSON: `JSON.parse` (which throws on bad input) stays in unverified code. An
Int checker parses decimal text, `Qty.parse(field.value)`, for form fields
and URL parameters.
`optional(c).from(x)` can't tell a valid `undefined` from a failure; use it
for fields.

## What is proved
- array and string indexes are in range, including `xs[i] = v` (JS would
  grow the array and leave holes) and `slice` (JS clamps, and counts negative
  indexes from the end)
- strings are never cut in the middle of a character, such as an emoji
- arrays never get longer than 2^32 − 1 elements, and string `+` never makes a
  string longer than 268,435,440 UTF-16 code units (the smallest engine
  limit); past these JS throws
- every value stored in an `Int<Lo, Hi>` (variable, parameter, return, constant) is in range
- `+ - *` never leave ±(2^53 − 1); `/` is exact and never divides by zero
- `requires` holds at every call (only functions that aren't exported may
  have one, so every call is in verified code); `ensures` and loop
  `invariant`s hold; loops terminate
- a `T | undefined` value is only read after it is known not to be `undefined`
- every `throw` is unreachable

Contracts are exact math (no overflow inside them).

A contract must make sense for every result its type allows, not only the
one the body returns: callers see the contract, not the body. So an index
into the result is bounded in the contract itself, which also tells callers
the index is safe to use:

```ts
ensures((r: Nat | undefined) => r === undefined || (r < xs.length && xs[r] > 0));
```

Multiplying two variables (`qty * price`) is nonlinear, which the solver
can't bound by itself. tsverify bounds the product with the factors' `Int`
ranges, so `Int<0, 1000> * Int<0, 1_000_000>` is proved to fit
`Int<0, 1_000_000_000>`. A wide factor gives a wide bound: check it and
narrow it first, as `scaled` in `examples/ok.verified.ts` does with
`const small = x as Int<-1_000_000_000, 1_000_000_000>`.

## The subset

Verified files are ordinary TypeScript, with less of it:

- **Types:** `Int<Lo, Hi>`, `boolean`, `string`, literal unions, `readonly T[]`,
  readonly records, tagged unions, and `T | undefined`.
- **Code:** functions, `const`/`let`, `if`, `switch`, loops, `throw`, template
  literals, spreads, `?.`, `??`, destructuring with `const`, and array methods
  such as `map`, `filter`, `find`, `reduce` and `toSorted`.
- **Contracts:** `requires`, `ensures`, `invariant`, `assert`, and spec
  functions, which define what a loop computes.
- **Not included:** classes, generics, `async`, `null`, recursion outside spec
  functions, functions as values, regular expressions, and changing an array
  other than a local one.

[docs/subset.md](docs/subset.md) is the full reference, including why the main
restrictions exist and what to write instead.

## Optional lint rules

Standard typescript-eslint and ESLint rules for unverified files, also usable
with oxlint. They catch the common ways to hand a verified function a value
its types don't allow, such as `150 as Percent` or an `any` from `JSON.parse`.
They are best-effort, and not part of the guarantee. Setup and the list of
rules: [docs/lint.md](docs/lint.md).

## What is trusted
- `src/translate.ts`: a JS construct is translated only where the Dafny
  model matches JS semantics exactly. A translation bug is a soundness bug.
  Its prelude (the Dafny models of JS operations) is proved by the tests, and
  also compiled and run against JS on several hundred inputs.
- Dafny and its solver.
- `tsc`: verified files must type-check; the translation reads their types.
- Arguments are plain data: no getters or Proxies, which can throw or change
  their answer, and which TypeScript accepts wherever a record or array is
  expected. Values from a checker's `from` always are.
- `src/lib.ts`: the checkers. They are plain TypeScript, tested against
  hostile input.
- The standard globals (`Math`, `Array.prototype`, …) aren't monkey-patched.

To work on tsverify itself, see [CONTRIBUTING.md](CONTRIBUTING.md).
