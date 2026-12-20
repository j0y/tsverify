// Project entry point: `*.verified.ts` files are proved. Everything else is
// left to the project's own linter, with the rules from `tsverify/eslint`.

import { relative, resolve } from "node:path";
import ts from "typescript";
import { type Diagnostic, verifyFile } from "./verify.ts";

/** Verified files are named `*.verified.ts` (or `.mts` / `.cts`), so linters can tell them apart by glob. */
export function isVerifiedPath(path: string): boolean {
  return /\.verified\.[mc]?ts$/.test(path);
}

/** The project's `*.verified.ts` files, from the tsconfig.json found from `dir` upward. */
export function projectVerifiedFiles(dir: string = process.cwd()): string[] {
  const config = ts.findConfigFile(dir, ts.sys.fileExists);
  if (!config) throw new Error(`no tsconfig.json found from ${dir}; pass the files to prove`);
  const read = ts.readConfigFile(config, ts.sys.readFile);
  if (read.error) throw new Error(ts.flattenDiagnosticMessageText(read.error.messageText, "\n"));
  const parsed = ts.parseJsonConfigFileContent(read.config, ts.sys, resolve(config, ".."));
  return parsed.fileNames
    .filter((f) => isVerifiedPath(f) && !f.split(/[\\/]/).includes("node_modules"))
    .map((f) => relative(process.cwd(), f));
}

export interface CheckResult {
  diagnostics: Diagnostic[];
  dafnyFiles: string[];
}

export function proveFiles(paths: string[], opts: { timeLimit?: number } = {}): CheckResult {
  const wrong = paths.filter((p) => !isVerifiedPath(p));
  if (wrong.length) {
    throw new Error(
      `only *.verified.ts files are proved (the lint config tells them apart by name): ${wrong.join(", ")}`,
    );
  }
  const diagnostics: Diagnostic[] = [];
  const dafnyFiles: string[] = [];
  for (const file of paths) {
    const r = verifyFile(file, opts);
    diagnostics.push(...r.diagnostics);
    if (r.dafnyFile) dafnyFiles.push(r.dafnyFile);
  }
  return { diagnostics, dafnyFiles };
}
