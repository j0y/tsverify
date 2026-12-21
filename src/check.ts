// Project entry point: `*.verified.ts` files are proved. Everything else is
// left to the project's own linter, with the rules from `tsverify/eslint`.

import { relative, resolve } from "node:path";
import ts from "typescript";
import { isVerifiedPath } from "./paths.ts";
import { type Diagnostic, verifyFile } from "./verify.ts";

export { isVerifiedPath } from "./paths.ts";

/**
 * The project's `*.verified.ts` files, from the tsconfig.json found from `dir`
 * upward and the projects it references (as in Vite's layout, where the root
 * tsconfig has no files of its own and references tsconfig.app.json).
 */
export function projectVerifiedFiles(dir: string = process.cwd()): string[] {
  const config = ts.findConfigFile(dir, ts.sys.fileExists);
  if (!config) throw new Error(`no tsconfig.json found from ${dir}; pass the files to prove`);
  const files = new Set<string>();
  const seen = new Set<string>();
  const visit = (path: string): void => {
    if (seen.has(path)) return;
    seen.add(path);
    const read = ts.readConfigFile(path, ts.sys.readFile);
    if (read.error) throw new Error(ts.flattenDiagnosticMessageText(read.error.messageText, "\n"));
    const parsed = ts.parseJsonConfigFileContent(read.config, ts.sys, resolve(path, ".."), undefined, path);
    for (const f of parsed.fileNames) {
      if (isVerifiedPath(f) && !f.split(/[\\/]/).includes("node_modules")) files.add(resolve(f));
    }
    for (const ref of parsed.projectReferences ?? []) visit(ts.resolveProjectReferencePath(ref));
  };
  visit(resolve(config));
  return [...files].map((f) => relative(process.cwd(), f));
}

export interface CheckResult {
  diagnostics: Diagnostic[];
  dafnyFiles: string[];
  /** Every file proved: those asked for, and the verified files they import. */
  proved: string[];
}

/**
 * Proves each file, and every verified file they import: a file's proof
 * assumes its imports, so they are proved in the same run. An error in an
 * imported file is reported once.
 */
export function proveFiles(paths: string[], opts: { timeLimit?: number } = {}): CheckResult {
  const wrong = paths.filter((p) => !isVerifiedPath(p));
  if (wrong.length) {
    throw new Error(
      `only *.verified.ts files are proved (the lint config tells them apart by name): ${wrong.join(", ")}`,
    );
  }
  const diagnostics: Diagnostic[] = [];
  const dafnyFiles: string[] = [];
  const queue = [...paths];
  const done = new Set<string>();
  const seen = new Set<string>();
  const proved: string[] = [];
  for (let file = queue.shift(); file !== undefined; file = queue.shift()) {
    if (done.has(resolve(file))) continue;
    done.add(resolve(file));
    proved.push(file);
    const r = verifyFile(file, opts);
    for (const d of r.diagnostics) {
      const key = `${resolve(d.file)}:${d.line}:${d.col}:${d.message}`;
      if (seen.has(key)) continue;
      seen.add(key);
      diagnostics.push(d);
    }
    if (r.dafnyFile) dafnyFiles.push(r.dafnyFile);
    queue.push(...r.deps);
  }
  return { diagnostics, dafnyFiles, proved };
}
