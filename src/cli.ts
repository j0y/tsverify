#!/usr/bin/env node
// Usage: tsverify [--emit] file.ts...
import { readFileSync } from "node:fs";
import { parseArgs } from "node:util";
import { verifyFile } from "./verify.ts";

const { values, positionals } = parseArgs({
  options: { emit: { type: "boolean" }, "time-limit": { type: "string" } },
  allowPositionals: true,
});
if (positionals.length === 0) {
  console.error("usage: tsverify [--emit] [--time-limit SECONDS] file.ts...");
  process.exit(2);
}

let failed = false;
for (const file of positionals) {
  const timeLimit = values["time-limit"] ? Number(values["time-limit"]) : undefined;
  let result;
  try {
    result = verifyFile(file, timeLimit === undefined ? {} : { timeLimit });
  } catch (e) {
    console.error(`tsverify: ${e instanceof Error ? e.message : String(e)}`);
    process.exit(2);
  }
  const lines = readFileSync(file, "utf8").split("\n");
  for (const d of result.diagnostics) {
    console.log(`${d.file}:${d.line}:${d.col}: error [${d.source}]: ${d.message}`);
    const src = lines[d.line - 1];
    if (src !== undefined) {
      console.log(`  ${src}`);
      console.log(`  ${" ".repeat(d.col - 1)}^`);
    }
  }
  if (values.emit && result.dafnyFile) console.log(`dafny: ${result.dafnyFile}`);
  if (result.diagnostics.length) failed = true;
  else console.log(`${file}: verified, no runtime errors possible`);
}
process.exit(failed ? 1 : 0);
