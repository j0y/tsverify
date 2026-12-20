#!/usr/bin/env node
// Usage: tsverify [--emit] [--time-limit SECONDS] [file.verified.ts...]
//
// Proves `*.verified.ts` files free of runtime errors. With no files, proves
// every `*.verified.ts` file of the tsconfig.json found from the current
// directory. Other files are checked by the project's linter (tsverify/eslint).
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { projectVerifiedFiles, proveFiles } from "./check.ts";
import type { Diagnostic } from "./verify.ts";

const { values, positionals } = parseArgs({
  options: {
    emit: { type: "boolean" },
    "time-limit": { type: "string" },
    help: { type: "boolean", short: "h" },
  },
  allowPositionals: true,
});
if (values.help) {
  console.log(`usage: tsverify [--emit] [--time-limit SECONDS] [file.verified.ts...]

Proves *.verified.ts files free of runtime errors (with Dafny). With no files,
proves every *.verified.ts file of the project (the tsconfig.json found from the
current directory). Other files are left to your linter: add the rules from
"tsverify/eslint" so no value gets into an Int<Lo, Hi> unchecked.

  --emit                print the paths of the generated Dafny files
  --time-limit SECONDS  Dafny time limit per proof (default 20)`);
  process.exit(0);
}

function print(diagnostics: Diagnostic[]): void {
  const sources = new Map<string, string[]>();
  for (const d of diagnostics) {
    console.log(`${d.file}:${d.line}:${d.col}: error [${d.source}]: ${d.message}`);
    if (!sources.has(d.file)) sources.set(d.file, readFileSync(d.file, "utf8").split("\n"));
    const src = sources.get(d.file)![d.line - 1];
    if (src !== undefined) {
      console.log(`  ${src}`);
      console.log(`  ${" ".repeat(d.col - 1)}^`);
    }
  }
}

try {
  const files = positionals.length ? positionals : projectVerifiedFiles();
  if (files.length === 0) {
    console.log("no *.verified.ts files found: nothing to prove");
    process.exit(0);
  }
  const timeLimit = values["time-limit"] ? Number(values["time-limit"]) : undefined;
  const result = proveFiles(files, timeLimit === undefined ? {} : { timeLimit });
  print(result.diagnostics);
  if (values.emit) for (const f of result.dafnyFiles) console.log(`dafny: ${f}`);
  const n = result.diagnostics.length;
  const plural = (k: number, word: string) => `${k} ${word}${k === 1 ? "" : "s"}`;
  console.log(
    n
      ? `${plural(n, "error")} in ${plural(result.proved.length, "verified file")}`
      : `${plural(result.proved.length, "file")} proved free of runtime errors`,
  );
  process.exit(n ? 1 : 0);
} catch (e) {
  console.error(`tsverify: ${e instanceof Error ? e.message : String(e)}`);
  process.exit(2);
}
