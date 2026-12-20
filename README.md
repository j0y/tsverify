# tsverify (prototype)

Proves that a subset of TypeScript cannot fail at runtime, SPARK-style.
Contracts are plain function calls, so `tsc`, editors and bundlers work
unchanged. Dafny is used only as the prover: the TS file runs as written.

```sh
mise install && mise run install
mise run verify examples/ok.ts      # proves it
mise run verify examples/bad.ts     # 9 deliberate bugs, reported at the TS line
mise run test                       # tsc + golden tests
node src/cli.ts --emit file.ts      # also print the path of the generated .dfy
```

```ts
import { type Int, type Nat, requires, ensures } from "tsverify";
type Percent = Int<0, 100>;

export function get(xs: readonly Percent[], i: Nat): Percent {
  requires(i < xs.length);
  return xs[i];          // proved in range
}
```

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
- Callers outside the verified code are not checked: they can pass
  out-of-range values or arrays with holes. Validate at the boundary.

## Layout
- `src/lib.ts`: runtime library (no-op contracts, `Int` types)
- `src/translate.ts`: subset checker + TS → Dafny translation, with span map
- `src/verify.ts`: type-check, translate, run Dafny, map errors back to TS
- `src/cli.ts`: command line
- `examples/`, `test/run.ts`: golden tests (`// expect:` comments)
