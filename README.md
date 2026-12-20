# tsverify (prototype)

Proves that a subset of TypeScript cannot fail at runtime, SPARK-style.
Contracts are plain function calls, so `tsc`, editors and bundlers work
unchanged. Dafny is used only as the prover: the TS file runs as written.

## Use it in a project

```sh
npm install -D github:<owner>/tsverify      # pin with #<tag or commit>
npx tsverify                                # check the whole project
npx tsverify src/a.ts src/b.ts              # or just these files
```

Files that start with a `// @tsverify` comment are **proved** free of runtime
errors. Every other file is **type-checked and linted**, so that no value gets
into an `Int` unchecked. With no arguments, the files come from the
`tsconfig.json` found from the current directory. The marker is explicit on
purpose: a marked file that leaves the subset is an error, not silently
demoted to lint. An unmarked file that fits the subset and fails lint gets a
hint to mark it.

npm builds `dist/` on install (the `prepare` script). Verified code imports
`tsverify` at runtime; everything it exports is a no-op, and its types
ship as `.d.ts`.

Dafny is found in this order:
1. `$DAFNY`, if set;
2. `dafny` on PATH;
3. through mise: `mise exec github:dafny-lang/dafny@4.11.0`, which
   downloads the tested Dafny version on first use. With mise installed
   there is nothing to set up.

## Develop

```sh
mise install && mise run install
mise run build                      # src/ → dist/ (tests import "tsverify" from dist/)
mise run verify examples/ok.ts      # proves it (it is marked // @tsverify)
mise run verify examples/bad.ts     # 10 deliberate bugs, reported at the TS line
mise run verify examples/caller-bad.ts   # lint: unchecked ways into an Int
mise run test                       # tsc + golden tests
node src/cli.ts --emit file.ts      # also print the path of the generated .dfy
```

```ts
// @tsverify
import { type Int, type Nat, intRange, requires } from "tsverify";
export type Percent = Int<0, 100>;
export const Percent = intRange(0, 100);   // runtime door, for unverified callers

export function get(xs: readonly Percent[], i: Nat): Percent {
  requires(i < xs.length);
  return xs[i];          // proved in range
}

export function avg(a: Percent, b: Percent): Percent {
  return Math.floor((a + b) / 2) as Percent;   // the cast is proved, not trusted
}
```

## Getting a value into an `Int`
`Int<Lo, Hi>` is a strict brand: `tsc` rejects a plain `number`, a float, a
bare literal or an `Int` of another range where an `Int<Lo, Hi>` is expected.
Nothing in the library throws; every way in is checked before the program
runs, or forced into a branch:

| Where | How | Checked by |
|---|---|---|
| verified code | `expr as Percent` | proof: the cast is a proof obligation |
| other code, value known when writing it | `85 as Percent`, `[1, 2] as Percent[]`, a narrower Int | lint: constants evaluated, anything else rejected |
| other code, value from outside | `Percent.from(x)` → `Percent \| undefined`, or `Percent.is(x)` | `tsc`: the caller must handle `undefined` |

The lint also rejects TypeScript's unsound spots where a wrong value
would get an Int type without a cast: `any` flowing into an Int, casts to
`never`, return-only generics (`load<Percent>()`), user type guards and
overload or `declare` signatures claiming Ints, `!` on `Percent | undefined`,
unchecked indexing into Int arrays, mutable `Percent[]` aliased as
`number[]`, and `@ts-ignore` / `@ts-expect-error` / `@ts-nocheck`. It uses
the project's `tsconfig.json`, and reports `tsc`'s own errors too.

## What is proved
- array indexes are in range
- every value stored in an `Int<Lo, Hi>` (variable, parameter, return) is in range
- `+ - *` never leave ±(2^53 − 1); `/` is exact and never divides by zero
- `requires` holds at every call, `ensures` and loop `invariant`s hold, loops terminate
- every `throw` is unreachable

Contracts are exact math (no overflow inside them), like SPARK's
overflow-eliminated mode.

## The subset
Types: `Int<Lo, Hi>` with any safe-integer bounds (plus `SafeInt`
and `Nat`), `boolean`,
`readonly T[]`. Statements: `const`/`let`, assignment, `+=` etc., `++`, `if`,
`while`, `for`, `break`, `return`, `throw`. Calls: functions in the same file,
`Math.floor/abs/min/max`. Anything else is reported as outside the subset.

## Trust boundary
- `src/translate.ts` is trusted: a JS construct is translated only where the
  Dafny model matches JS semantics exactly.
- `npx tsverify` must pass on the whole project: the proofs, the lint and
  `tsc` each rely on the others.
- Not checked: JavaScript or `.d.ts` files of other packages that claim to
  return Ints, `Object.defineProperty`-style mutation, and holes made by
  setting `length` on an Int array (`xs.length = 5`).

## Layout
- `src/lib.ts`: runtime library (no-op contracts, `Int` types)
- `src/translate.ts`: subset checker + TS → Dafny translation, with span map
- `src/verify.ts`: type-check, translate, run Dafny, map errors back to TS
- `src/lint.ts`: lint for unmarked files
- `src/check.ts`: project files, `// @tsverify` marker, prove or lint each file
- `src/cli.ts`: command line
- `examples/`, `test/run.ts`: golden tests (`// expect:` comments);
  `examples/caller*.ts` are lint tests, `examples/tsc-errors/` must fail `tsc`
