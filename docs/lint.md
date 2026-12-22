# Optional lint rules

Best-effort hygiene for unverified files, all standard typescript-eslint and
ESLint rules. They catch the common ways to hand a verified function a
value its types don't allow; they don't make unverified code sound, and are
not part of the guarantee.

| Rule | Catches |
|---|---|
| `@typescript-eslint/no-unsafe-type-assertion` | `n as Percent`, `x as unknown as Percent`, `x as never` |
| `@typescript-eslint/no-unsafe-assignment`, `-argument`, `-return`, `-call`, `-member-access` | `any` (e.g. from `JSON.parse`) passed as an Int |
| `@typescript-eslint/no-non-null-assertion` | `Percent.from(x)!` |
| `@typescript-eslint/ban-ts-comment` (all `@ts-` directives) | `@ts-ignore` hiding a type error |
| `@typescript-eslint/no-unnecessary-type-parameters` | `load<Percent>()`, a cast in disguise |
| `@typescript-eslint/no-deprecated` | `sum(xs, n)`, a call to an exported spec function, which gives `undefined` typed as a number. `spec` marks these calls `@deprecated`, so an editor may strike them out in contracts too. The rule reports other deprecated APIs as well |
| `no-restricted-syntax` on computed member access and array destructuring | `xs[i]` and `const [a] = xs` reading `undefined` typed as `Percent`. This rule is syntax-only, so it also flags safe tuple destructuring such as `for (const [i, x] of xs.entries())` |

Not caught: user type guards (`x is Percent`), overload and `declare`
signatures claiming Ints, mutable `Percent[]` aliased as `number[]`, `.d.ts`
files of other packages claiming Ints, and holes made by setting `length`.

Verified files use casts and indexing (both proved), so
`no-unsafe-type-assertion` and `no-restricted-syntax` must skip
`**/*.verified.ts`.

## ESLint

The package exports the rules as a config.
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

## Oxlint

Tested with 1.98, `--type-aware` with `oxlint-tsgolint`, on TypeScript 7.1.
The same rules are under `typescript/`. Oxlint has no
`no-restricted-syntax`, so unchecked indexing isn't caught. It skips what
`.gitignore` lists but not `node_modules` on its own, hence the
`ignorePatterns` (without them it lints every dependency, for minutes).
```sh
npm install -D oxlint oxlint-tsgolint
npx oxlint --type-aware
```
```json
{
  "ignorePatterns": ["node_modules/"],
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
    "typescript/no-unnecessary-type-parameters": "error",
    "typescript/no-deprecated": "error"
  },
  "overrides": [
    { "files": ["**/*.verified.ts"], "rules": { "typescript/no-unsafe-type-assertion": "off", "typescript/no-deprecated": "off" } }
  ]
}
```
