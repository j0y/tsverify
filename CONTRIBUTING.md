# Develop

```sh
mise install && mise run install
mise run build                              # src/ → dist/ (tests import "tsverify" from dist/)
mise run verify examples/ok.verified.ts     # proves it
mise run verify examples/bad.verified.ts    # 11 deliberate bugs, reported at the TS line
npx eslint examples/                        # the optional rules (caller-bad.ts: 14 errors)
mise run test                               # tsc + golden tests (prover and ESLint)
node src/cli.ts --emit file.verified.ts     # also print the path of the generated .dfy
```
