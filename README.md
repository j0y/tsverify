# tsverify (prototype)

Proves that a subset of TypeScript cannot fail at runtime, SPARK-style.
Contracts are plain function calls, so `tsc`, editors and bundlers work
unchanged. Dafny is used only as the prover: the TS file runs as written.

## Use it in a project

```sh
npm install -D github:<owner>/tsverify      # pin with #<tag or commit>
npx tsverify                                # prove every *.verified.ts file
npx tsverify src/grades.verified.ts         # or just these
```

- **`*.verified.ts` files are proved** free of runtime errors by `tsverify`.
  They must stay inside the subset; anything else is an error.
- **Every other file is checked by your own linter**, with the standard rules
  below, so that no value gets into an `Int` unchecked. tsverify ships no
  linter of its own.

The marker is the file name so that linters, which select files by glob, can
tell verified files apart: their casts and indexes are proved, so two lint
rules skip them.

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
import { type Int, type Nat, intRange, requires } from "tsverify";
export type Percent = Int<0, 100>;
export const Percent = intRange(0, 100);   // Percent.from / Percent.is, for other files
export const PASSING = 60 as Percent;      // constants are proved here

export function get(xs: readonly Percent[], i: Nat): Percent {
  requires(i < xs.length);
  return xs[i];                                 // proved in range
}

export function avg(a: Percent, b: Percent): Percent {
  return Math.floor((a + b) / 2) as Percent;   // the cast is proved, not trusted
}
```

```ts
// app.ts: linted
import { avg, PASSING, Percent } from "./grades.verified.ts";

export function averageWith(input: string): Percent | "invalid" {
  const p = Percent.from(Number(input));   // Percent | undefined, never throws
  if (p === undefined) return "invalid";   // tsc makes you handle it
  return avg(p, PASSING);
}
```

## Getting a value into an `Int`
`Int<Lo, Hi>` is a strict brand: `tsc` rejects a plain `number`, a float, a
bare literal or an `Int` of another range where an `Int<Lo, Hi>` is expected.
Nothing in the library throws; every way in is checked before the program
runs, or forced into a branch:

| Where | How | Checked by |
|---|---|---|
| `*.verified.ts` | `expr as Percent`, including constants (`export const PASSING = 60 as Percent`) | `tsverify`: each cast is a proof obligation |
| other files, value from a verified file | import the function or constant | `tsc` |
| other files, value from outside | `Percent.from(x)` → `Percent \| undefined`, or `Percent.is(x)` | `tsc`: the caller must handle `undefined` |

Casts, `any`, `!` and unchecked indexing are forbidden outside verified files
by the lint rules below, so there is no other way in.

## Lint rules for unverified files

All standard ESLint / typescript-eslint rules, with type information:

| Rule | Stops |
|---|---|
| `@typescript-eslint/no-unsafe-type-assertion` | `n as Percent`, `x as unknown as Percent`, `x as never` |
| `@typescript-eslint/no-unsafe-assignment`, `-argument`, `-return`, `-call`, `-member-access` | `any` (e.g. from `JSON.parse`) flowing into an Int |
| `@typescript-eslint/no-non-null-assertion` | `Percent.from(x)!` |
| `@typescript-eslint/ban-ts-comment` (all `@ts-` directives) | `@ts-ignore` hiding the type error that keeps a float out |
| `@typescript-eslint/no-unnecessary-type-parameters` | `load<Percent>()`: a return-only generic is a cast in disguise |
| `no-restricted-syntax` on computed member access and array destructuring | `xs[i]`, `const [a] = xs`: can read `undefined` typed as `Percent`. Use `xs.at(i)` |

Skip `no-unsafe-type-assertion` and `no-restricted-syntax` for `**/*.verified.ts`.

**ESLint**: the package exports them as a config.
```js
// eslint.config.js
import tseslint from "typescript-eslint";
import tsverify from "tsverify/eslint";

export default tseslint.config(
  { ignores: ["eslint.config.js"] },
  ...tseslint.configs.recommendedTypeChecked,
  { languageOptions: { parserOptions: { projectService: true, tsconfigRootDir: import.meta.dirname } } },
  ...tsverify.configs.recommended,   // the rules above, for every file but *.verified.ts
);
```

**Oxlint** (tested with 1.98, `--type-aware` with `oxlint-tsgolint`): the
same rules under `typescript/`, except `no-restricted-syntax`, which Oxlint
does not have, so **unchecked indexing is not caught**; run ESLint for that
rule, or review indexing by hand.
```json
{
  "plugins": ["typescript"],
  "rules": {
    "typescript/no-unsafe-type-assertion": "error",
    "typescript/no-unsafe-assignment": "error",
    "typescript/no-unsafe-argument": "error",
    "typescript/no-unsafe-return": "error",
    "typescript/no-unsafe-call": "error",
    "typescript/no-unsafe-member-access": "error",
    "typescript/no-non-null-assertion": "error",
    "typescript/ban-ts-comment": ["error", { "ts-ignore": true, "ts-expect-error": true, "ts-nocheck": true }],
    "typescript/no-unnecessary-type-parameters": "error"
  },
  "overrides": [
    { "files": ["**/*.verified.ts"], "rules": { "typescript/no-unsafe-type-assertion": "off" } }
  ]
}
```

## What is proved
- array indexes are in range
- every value stored in an `Int<Lo, Hi>` (variable, parameter, return, constant) is in range
- `+ - *` never leave ±(2^53 − 1); `/` is exact and never divides by zero
- `requires` holds at every call, `ensures` and loop `invariant`s hold, loops terminate
- every `throw` is unreachable

Contracts are exact math (no overflow inside them), like SPARK's
overflow-eliminated mode.

## The subset
Types: `Int<Lo, Hi>` with any safe-integer bounds (plus `SafeInt`
and `Nat`), `boolean`, `readonly T[]`. Statements: `const`/`let`,
assignment, `+=` etc., `++`, `if`, `while`, `for`, `break`, `return`,
`throw`. Expressions: integer and array literals (no spreads or holes),
arithmetic, comparisons, `as Int<…>`. Calls: functions in the same file,
`Math.floor/abs/min/max`. Anything else is reported as outside the subset.

## Trust boundary
- `src/translate.ts` is trusted: a JS construct is translated only where the
  Dafny model matches JS semantics exactly.
- `tsverify`, `tsc` and the lint rules must all pass: each relies on the others.
- Only `*.verified.ts` files are free of runtime errors. In other files the
  rules only keep Ints honest; anything else can still throw (`JSON.parse`,
  a property of `undefined`, a library call).
- Not caught by the rules: user type guards (`x is Percent`), overload and
  `declare` signatures claiming Ints, mutable `Percent[]` aliased as
  `number[]`, `.d.ts` files of other packages claiming Ints, and holes made
  by setting `length` on an Int array.

## Develop

```sh
mise install && mise run install
mise run build                              # src/ → dist/ (tests import "tsverify" from dist/)
mise run verify examples/ok.verified.ts     # proves it
mise run verify examples/bad.verified.ts    # 11 deliberate bugs, reported at the TS line
npx eslint examples/                        # the recommended rules (caller-bad.ts: 13 errors)
mise run test                               # tsc + golden tests (prover and ESLint)
node src/cli.ts --emit file.verified.ts     # also print the path of the generated .dfy
```

## Layout
- `src/lib.ts`: runtime library (no-op contracts, `Int` types, `intRange`)
- `src/translate.ts`: subset checker + TS → Dafny translation, with span map
- `src/verify.ts`: type-check, translate, run Dafny, map errors back to TS
- `src/check.ts`: find and prove the project's `*.verified.ts` files
- `src/eslint.ts`: the recommended lint rules, exported as `tsverify/eslint`
- `src/cli.ts`: command line
- `examples/`, `test/run.ts`: golden tests (`// expect:` comments);
  `examples/caller*.ts` are lint tests, `examples/tsc-errors/` must fail `tsc`
