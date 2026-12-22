// Optional lint rules for code that is not proved (every file except
// `*.verified.ts`). All are standard ESLint / typescript-eslint rules. They
// close the most common ways unverified code could break a verified file's
// contract (casts to Int types, `any`, `!`, unchecked indexing, calls to spec functions), but they are
// best-effort hygiene: TypeScript is unsound, and tsverify makes no claim about
// unverified code. The guarantee is only for `*.verified.ts` files, given
// inputs that match their parameter types and `requires`.
//
// Needs typescript-eslint with type information, e.g.
// `tseslint.configs.recommendedTypeChecked` plus `parserOptions.projectService`.
//
//   import tseslint from "typescript-eslint";
//   import tsverify from "tsverify/eslint";
//   export default tseslint.config(
//     ...tseslint.configs.recommendedTypeChecked,
//     { languageOptions: { parserOptions: { projectService: true } } },
//     ...tsverify.configs.recommended,
//   );

/** Files that `tsverify` proves; the lint rules below skip them. */
export const verifiedFiles = ["**/*.verified.ts", "**/*.verified.mts", "**/*.verified.cts"];

const indexMessage =
  "`a[i]` is unchecked: on an array it can read `undefined` typed as the element. " +
  "Use `xs.at(i)` and handle `undefined` (in *.verified.ts files, indexes are proved instead).";

/** Rules for unverified files. Plain data, so it also documents what to set in other linters. */
export const rules = {
  // Casts: `n as Percent`, `x as unknown as Percent`, `x as never`.
  "@typescript-eslint/no-unsafe-type-assertion": "error",
  // `any` flowing anywhere, including into an Int (e.g. from JSON.parse).
  "@typescript-eslint/no-unsafe-assignment": "error",
  "@typescript-eslint/no-unsafe-argument": "error",
  "@typescript-eslint/no-unsafe-return": "error",
  "@typescript-eslint/no-unsafe-call": "error",
  "@typescript-eslint/no-unsafe-member-access": "error",
  // `Percent.from(x)!` skips the `undefined` check.
  "@typescript-eslint/no-non-null-assertion": "error",
  // `@ts-ignore` and friends can hide the type error that keeps a float out of an Int.
  "@typescript-eslint/ban-ts-comment": [
    "error",
    { "ts-ignore": true, "ts-expect-error": true, "ts-nocheck": true, "ts-check": false },
  ],
  // `function load<T>(): T` is a cast in disguise: `load<Percent>()`.
  "@typescript-eslint/no-unnecessary-type-parameters": "error",
  // Calls to an exported spec function, which returns `undefined` in JS: `spec` marks them deprecated.
  "@typescript-eslint/no-deprecated": "error",
  // Unchecked reads: `xs[i]`, `xs[0]`, `const [a] = xs`. String-literal keys (`o["k"]`) are allowed.
  "no-restricted-syntax": [
    "error",
    { selector: "MemberExpression[computed=true]:not([property.value=/.*/])", message: indexMessage },
    { selector: "ArrayPattern", message: "Array destructuring is unchecked: use `xs.at(i)` and handle `undefined`." },
  ],
} as const;

export const configs = {
  recommended: [{ name: "tsverify/recommended", files: ["**/*.ts", "**/*.mts", "**/*.cts"], ignores: verifiedFiles, rules }],
};

export default { configs, rules, verifiedFiles };
