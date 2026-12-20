#!/usr/bin/env node
// Usage: tsverify [--emit] [--time-limit SECONDS] [file.ts...]
//
// Files marked `// @tsverify` are proved free of runtime errors; all other
// files are type-checked and linted for unchecked ways into an Int. With no
// files, checks every file of the tsconfig.json found from the current directory.
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { checkFiles, projectFiles } from "./check.ts";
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
  console.log(`usage: tsverify [--emit] [--time-limit SECONDS] [file.ts...]

Files whose leading comments include \`// @tsverify\` are proved free of
runtime errors (with Dafny). Every other file is type-checked and linted, so
that no value gets into an Int<Lo, Hi> unchecked. With no files, checks the
project of the tsconfig.json found from the current directory.

  --emit               print the paths of the generated Dafny files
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
  const files = positionals.length ? positionals : projectFiles();
  const timeLimit = values["time-limit"] ? Number(values["time-limit"]) : undefined;
  const result = checkFiles(files, timeLimit === undefined ? {} : { timeLimit });
  print(result.diagnostics);
  if (values.emit) for (const f of result.dafnyFiles) console.log(`dafny: ${f}`);
  const n = result.diagnostics.length;
  console.log(
    `${result.verified.length} verified, ${result.linted.length} linted: ` +
      (n ? `${n} error${n === 1 ? "" : "s"}` : "no runtime errors possible, no unchecked Ints"),
  );
  process.exit(n ? 1 : 0);
} catch (e) {
  console.error(`tsverify: ${e instanceof Error ? e.message : String(e)}`);
  process.exit(2);
}
