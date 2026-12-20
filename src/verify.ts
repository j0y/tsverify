import { spawnSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, resolve } from "node:path";
import ts from "typescript";
import { nodeAt, Translator, type Translation } from "./translate.ts";

export interface Diagnostic {
  file: string;
  line: number; // 1-based
  col: number; // 1-based
  message: string;
  source: "typescript" | "subset" | "proof";
}

export interface Result {
  diagnostics: Diagnostic[];
  /** Path of the generated Dafny file, if verification got that far. */
  dafnyFile?: string;
}

const COMPILER_OPTIONS: ts.CompilerOptions = {
  target: ts.ScriptTarget.ES2023,
  module: ts.ModuleKind.NodeNext,
  moduleResolution: ts.ModuleResolutionKind.NodeNext,
  strict: true,
  noEmit: true,
  allowImportingTsExtensions: true,
  exactOptionalPropertyTypes: true,
  types: [],
};

export function verifyFile(path: string, opts: { timeLimit?: number } = {}): Result {
  const file = resolve(path);
  const program = ts.createProgram([file], COMPILER_OPTIONS);
  const sf = program.getSourceFile(file);
  if (!sf) throw new Error(`cannot read ${file}`);

  const at = (node: ts.Node) => sf.getLineAndCharacterOfPosition(node.getStart(sf));
  const diag = (node: ts.Node, message: string, source: Diagnostic["source"]): Diagnostic => {
    const p = at(node);
    return { file: path, line: p.line + 1, col: p.character + 1, message, source };
  };

  // 1. It must be valid TypeScript first.
  const tsDiags = ts.getPreEmitDiagnostics(program, sf);
  if (tsDiags.length) {
    return {
      diagnostics: tsDiags.map((d) => {
        const p = d.file && d.start !== undefined ? d.file.getLineAndCharacterOfPosition(d.start) : { line: 0, character: 0 };
        return {
          file: path,
          line: p.line + 1,
          col: p.character + 1,
          message: ts.flattenDiagnosticMessageText(d.messageText, "\n"),
          source: "typescript",
        };
      }),
    };
  }

  // 2. It must stay inside the verified subset.
  const tr = new Translator(sf, program.getTypeChecker()).run();
  if (tr.problems.length) {
    return { diagnostics: tr.problems.map((p) => diag(p.node, p.message, "subset")) };
  }

  // 3. Dafny must prove it.
  const dir = mkdtempSync(join(tmpdir(), "tsverify-"));
  const dafnyFile = join(dir, "out.dfy");
  writeFileSync(dafnyFile, tr.dafny);
  const run = spawnSync(
    "dafny",
    ["verify", "--verification-time-limit", String(opts.timeLimit ?? 20), dafnyFile],
    { encoding: "utf8" },
  );
  if (run.error) {
    throw new Error(`could not run dafny (${run.error.message}); run through \`mise exec --\` or activate mise`);
  }
  const output = run.stdout + run.stderr;
  const diagnostics = parseDafny(output, tr, diag);
  if (run.status !== 0 && diagnostics.length === 0) {
    throw new Error(`dafny failed without reporting a location:\n${output}`);
  }
  return { diagnostics, dafnyFile };
}

interface DafnyEntry {
  kind: "Error" | "Related location";
  line: number;
  col: number;
  message: string;
  related: DafnyEntry[];
}

function parseDafny(
  output: string,
  tr: Translation,
  diag: (node: ts.Node, message: string, source: Diagnostic["source"]) => Diagnostic,
): Diagnostic[] {
  const entries: DafnyEntry[] = [];
  const re = /^.*\.dfy\((\d+),(\d+)\): (Error|Related location): (.*)$/;
  for (const line of output.split("\n")) {
    const m = re.exec(line);
    if (!m) continue;
    const entry: DafnyEntry = {
      kind: m[3] as DafnyEntry["kind"],
      line: Number(m[1]),
      col: Number(m[2]) + 1, // Dafny columns are 0-based
      message: m[4]!,
      related: [],
    };
    if (entry.kind === "Error") entries.push(entry);
    else entries.at(-1)?.related.push(entry);
  }

  const out: Diagnostic[] = [];
  const seen = new Set<string>();
  for (const e of entries) {
    const node = nodeAt(tr.spans, e.line, e.col);
    if (!node) {
      out.push({ file: "<prelude>", line: e.line, col: e.col, message: e.message, source: "proof" });
      continue;
    }
    const d = diag(node, explain(e, node, tr, diag), "proof");
    const key = `${d.line}:${d.col}:${d.message}`;
    if (seen.has(key)) continue;
    seen.add(key);
    out.push(d);
  }
  return out.sort((a, b) => a.line - b.line || a.col - b.col);
}

/** Rewrites Dafny's message in terms of the TypeScript source. */
function explain(
  e: DafnyEntry,
  node: ts.Node,
  tr: Translation,
  diag: (node: ts.Node, message: string, source: Diagnostic["source"]) => Diagnostic,
): string {
  const hints: string[] = [];
  const userRefs: string[] = [];
  for (const r of e.related) {
    if (r.line <= tr.preludeLines) {
      const h = tr.preludeHints.get(r.line);
      if (h) hints.push(h);
    } else {
      const rn = nodeAt(tr.spans, r.line, r.col);
      if (rn) userRefs.push(`line ${diag(rn, "", "proof").line}`);
    }
  }
  const see = userRefs.length ? ` (see ${[...new Set(userRefs)].join(", ")})` : "";
  const typeName = (m: string) => {
    const name = /'([^']+)'/.exec(m)?.[1] ?? "";
    return tr.typeNames.get(name) ?? name;
  };
  const m = e.message;

  if (/index out of range/.test(m)) return "index may be out of range";
  if (/subset type constraint|subset constraints/.test(m)) return `value may be outside ${typeName(m)}`;
  if (/precondition/.test(m)) {
    if (hints.length) return [...new Set(hints)].join("; ");
    return `precondition of the called function may not hold${see}`;
  }
  if (/postcondition/.test(m)) return `postcondition (ensures) may not hold${see}`;
  if (/assertion might not hold/.test(m)) {
    if (ts.isThrowStatement(node)) return "this `throw` may be reachable; prove it can't happen (e.g. with requires)";
    return "assertion may not hold";
  }
  if (/loop invariant/.test(m) || /invariant/.test(m)) return m.replace("could not be proved", "may not hold");
  return m + see;
}
