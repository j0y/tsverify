// One entry point for a whole project: files marked `// @tsverify` are proved,
// every other file is type-checked and linted.

import { readFileSync } from "node:fs";
import { relative, resolve } from "node:path";
import ts from "typescript";
import { lintFiles } from "./lint.ts";
import { type Diagnostic, inSubset, verifyFile } from "./verify.ts";

/** The comment that marks a file as verified, in its leading comments: `// @tsverify`. */
export const MARKER = "@tsverify";

export function isVerifiedSource(text: string): boolean {
  const start = ts.getShebang(text)?.length ?? 0;
  const comments = ts.getLeadingCommentRanges(text, start) ?? [];
  const re = new RegExp(`^(//|/\\*)\\s*${MARKER}\\b`);
  return comments.some((c) => re.test(text.slice(c.pos, c.end)));
}

/** The project's own source files, from the tsconfig.json found from `dir` upward. */
export function projectFiles(dir: string = process.cwd()): string[] {
  const config = ts.findConfigFile(dir, ts.sys.fileExists);
  if (!config) throw new Error(`no tsconfig.json found from ${dir}; pass the files to check`);
  const read = ts.readConfigFile(config, ts.sys.readFile);
  if (read.error) throw new Error(ts.flattenDiagnosticMessageText(read.error.messageText, "\n"));
  const parsed = ts.parseJsonConfigFileContent(read.config, ts.sys, resolve(config, ".."));
  return parsed.fileNames
    .filter((f) => !f.endsWith(".d.ts") && !f.split(/[\\/]/).includes("node_modules"))
    .map((f) => relative(process.cwd(), f));
}

export interface CheckResult {
  diagnostics: Diagnostic[];
  verified: string[];
  linted: string[];
  dafnyFiles: string[];
}

export function checkFiles(paths: string[], opts: { timeLimit?: number } = {}): CheckResult {
  const verified: string[] = [];
  const linted: string[] = [];
  for (const p of paths) (isVerifiedSource(readFileSync(p, "utf8")) ? verified : linted).push(p);

  const diagnostics: Diagnostic[] = [];
  const dafnyFiles: string[] = [];
  for (const file of verified) {
    const r = verifyFile(file, opts);
    diagnostics.push(...r.diagnostics);
    if (r.dafnyFile) dafnyFiles.push(r.dafnyFile);
  }
  if (linted.length) {
    const lint = lintFiles(linted, { typecheck: true });
    // A file that fits the subset but fails lint was probably meant to be proved.
    for (const file of new Set(lint.map((d) => d.file))) {
      if (inSubset(file)) {
        diagnostics.push({
          file,
          line: 1,
          col: 1,
          message: `this file is inside the verified subset: add \`// ${MARKER}\` at the top to prove it instead of linting it`,
          source: "lint",
        });
      }
    }
    diagnostics.push(...lint);
  }
  return { diagnostics, verified, linted, dafnyFiles };
}
