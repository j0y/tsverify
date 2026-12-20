// Lints the unverified examples with the rules this package recommends, set up
// the way a project using tsverify would. (The tool's own src/ and test/ are
// not held to them.)
import tseslint from "typescript-eslint";
import tsverify from "tsverify/eslint";

export default tseslint.config(
  { ignores: ["dist/", "src/", "test/", "examples/tsc-errors/", "eslint.config.js"] },
  tseslint.configs.base,
  {
    files: ["**/*.ts"], // the project's own rules would go here too, for verified files as well
    languageOptions: { parserOptions: { projectService: true, tsconfigRootDir: import.meta.dirname } },
  },
  ...tsverify.configs.recommended,
);
