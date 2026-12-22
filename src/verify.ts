import { spawnSync } from "node:child_process";
import { mkdtempSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join, relative, resolve } from "node:path";
import ts from "typescript";
import { isVerifiedPath } from "./paths.ts";
import { nodeAt, preludeDafny, Translator, type Translation } from "./translate.ts";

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
  /** The verified files it imports, directly or not: its proof assumes they are proved too. */
  deps: string[];
}

export const COMPILER_OPTIONS: ts.CompilerOptions = {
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
  const checker = program.getTypeChecker();

  const name = (f: ts.SourceFile) => (f === sf ? path : relative(process.cwd(), f.fileName));
  const diag = (node: ts.Node, message: string, source: Diagnostic["source"]): Diagnostic => {
    const f = node.getSourceFile();
    const p = f.getLineAndCharacterOfPosition(node.getStart(f));
    return { file: name(f), line: p.line + 1, col: p.character + 1, message, source };
  };

  // The verified files this one imports, each after its own imports.
  const { order, cycle } = verifiedImports(sf, checker);
  if (cycle) {
    return { diagnostics: [diag(cycle, "verified files may not import each other in a cycle", "subset")], deps: [] };
  }
  const deps = order.filter((f) => f !== sf).map(name);

  // 1. They must be valid TypeScript first.
  const tsDiags = order.flatMap((f) => ts.getPreEmitDiagnostics(program, f));
  if (tsDiags.length) {
    return {
      deps,
      diagnostics: tsDiags.map((d) => {
        const p = d.file && d.start !== undefined ? d.file.getLineAndCharacterOfPosition(d.start) : { line: 0, character: 0 };
        return {
          file: d.file ? name(d.file) : path,
          line: p.line + 1,
          col: p.character + 1,
          message: ts.flattenDiagnosticMessageText(d.messageText, "\n"),
          source: "typescript",
        };
      }),
    };
  }

  // 2. They must stay inside the verified subset.
  const tr = new Translator(order, checker).run();
  if (tr.problems.length) {
    return { deps, diagnostics: tr.problems.map((p) => diag(p.node, p.message, "subset")) };
  }

  // 3. Dafny must prove this file. Its imports are proved as files of their
  // own (`proveFiles` adds them), so here they are only assumed.
  const dir = mkdtempSync(join(tmpdir(), "tsverify-"));
  const dafnyFile = join(dir, "out.dfy");
  writeFileSync(dafnyFile, tr.dafny);
  const run = runDafny([
    "verify",
    "--verification-time-limit", String(opts.timeLimit ?? 20),
    `--filter-symbol=${tr.filter}`,
    dafnyFile,
  ]);
  const output = run.stdout + run.stderr;
  const diagnostics = parseDafny(output, tr, diag);
  if (run.status !== 0 && diagnostics.length === 0) {
    throw new Error(`dafny failed without reporting a location:\n${output}`);
  }
  // A filter that selects nothing would "prove" every file: never accept that.
  const verified = Number(/finished with (\d+) verified/.exec(output)?.[1] ?? "0");
  if (tr.obligations > 0 && verified === 0 && diagnostics.length === 0) {
    throw new Error(`dafny verified nothing in ${path}, which has functions or constants:\n${output}`);
  }
  return { diagnostics, dafnyFile, deps };
}

/** Proves the prelude's own functions and lemmas; returns Dafny's output, or throws. */
export function verifyPrelude(): string {
  const dir = mkdtempSync(join(tmpdir(), "tsverify-"));
  const file = join(dir, "prelude.dfy");
  writeFileSync(file, preludeDafny());
  const run = runDafny(["verify", file]);
  const output = run.stdout + run.stderr;
  if (run.status !== 0 || !/finished with [1-9]\d* verified, 0 errors/.test(output)) {
    throw new Error(`the prelude does not verify:\n${output}`);
  }
  return output;
}

/**
 * Compiles and runs the prelude with `main` as the body of `Main`, for
 * testing the model against JS: returns what it prints.
 */
export function runPrelude(main: string): string {
  const dir = mkdtempSync(join(tmpdir(), "tsverify-"));
  const file = join(dir, "check.dfy");
  writeFileSync(file, `${preludeDafny()}\nmodule TSV_Check {\nimport opened TSV_Prelude\nmethod Main() {\n${main}\n}\n}\n`);
  const run = runDafny(["run", "--no-verify", file]);
  if (run.status !== 0) throw new Error(`dafny run failed:\n${run.stdout}${run.stderr}`);
  return run.stdout.replace(/^Dafny program verifier.*\n+/m, "");
}

/**
 * `sf` and the `*.verified.ts` files it imports, directly or not, each after
 * the files it imports; or the import that closes a cycle.
 */
function verifiedImports(sf: ts.SourceFile, checker: ts.TypeChecker): { order: ts.SourceFile[]; cycle?: ts.Node } {
  const order: ts.SourceFile[] = [];
  const state = new Map<ts.SourceFile, "visiting" | "done">();
  let cycle: ts.Node | undefined;
  const visit = (f: ts.SourceFile): void => {
    state.set(f, "visiting");
    for (const st of f.statements) {
      if (!ts.isImportDeclaration(st)) continue;
      const target = checker.getSymbolAtLocation(st.moduleSpecifier)?.valueDeclaration;
      if (!target || !ts.isSourceFile(target) || !isVerifiedPath(target.fileName)) continue;
      const s = state.get(target);
      if (s === "visiting") cycle ??= st;
      else if (!s) visit(target);
    }
    state.set(f, "done");
    order.push(f);
  };
  visit(sf);
  return cycle ? { order, cycle } : { order };
}

/** The Dafny version tsverify is tested against, fetched through mise when no `dafny` is installed. */
export const DAFNY_VERSION = "4.11.0";
const MISE_DAFNY = `github:dafny-lang/dafny@${DAFNY_VERSION}`;

/**
 * Runs Dafny, found in this order: `$DAFNY`, `dafny` on PATH, then
 * `mise exec github:dafny-lang/dafny@<DAFNY_VERSION>` (mise downloads it once).
 */
function runDafny(args: string[]) {
  const opts = { encoding: "utf8", maxBuffer: 64 * 1024 * 1024 } as const;
  const explicit = process.env["DAFNY"];
  if (explicit) {
    const run = spawnSync(explicit, args, opts);
    if (run.error) throw new Error(`could not run $DAFNY (${explicit}): ${run.error.message}`);
    return run;
  }
  const onPath = spawnSync("dafny", args, opts);
  if (!isNotFound(onPath.error)) {
    if (onPath.error) throw new Error(`could not run dafny: ${onPath.error.message}`);
    return onPath;
  }
  const viaMise = spawnSync("mise", ["exec", MISE_DAFNY, "--", "dafny", ...args], opts);
  if (isNotFound(viaMise.error)) {
    throw new Error(
      `dafny not found. Install mise (https://mise.jdx.dev) and tsverify fetches Dafny ${DAFNY_VERSION} itself, ` +
        `or put dafny on PATH, or set $DAFNY to its path.`,
    );
  }
  if (viaMise.error) throw new Error(`could not run dafny through mise: ${viaMise.error.message}`);
  return viaMise;
}

function isNotFound(e: Error | undefined): boolean {
  return (e as NodeJS.ErrnoException | undefined)?.code === "ENOENT";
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

/** \`ensures\` or \`requires\` when \`node\` is inside one. */
function contractOf(node: ts.Node): "ensures" | "requires" | undefined {
  for (let n: ts.Node | undefined = node; n; n = n.parent) {
    if (ts.isCallExpression(n) && ts.isIdentifier(n.expression)) {
      const name = n.expression.text;
      if (name === "ensures" || name === "requires") return name;
    }
    if (ts.isFunctionDeclaration(n)) return undefined;
  }
  return undefined;
}

/**
 * Rewrites Dafny's message in terms of the TypeScript source. An index in a
 * contract must be in range for every result (or argument) the types allow:
 * the contract is all a caller sees, so it has to state the bound itself.
 */
function explain(
  e: DafnyEntry,
  node: ts.Node,
  tr: Translation,
  diag: (node: ts.Node, message: string, source: Diagnostic["source"]) => Diagnostic,
): string {
  const m = explainBare(e, node, tr, diag);
  const contract = /index may be out of range|value may be `undefined`/.test(m) ? contractOf(node) : undefined;
  if (contract === "ensures") {
    return `${m}: a contract must make sense for every result its type allows, not just the one returned (callers see only the contract), so bound it first: \`r === undefined || (r < xs.length && ...)\``;
  }
  if (contract === "requires") {
    return `${m}: a precondition must make sense for every argument, so bound it first: \`i < xs.length && ...\``;
  }
  return m;
}

function explainBare(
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
    // `JsArray<Int_0_9>` reads as `readonly Int<0, 9>[]`.
    const ts = (n: string): string => {
      const arr = /^JsArray<(.*)>$/.exec(n);
      if (arr) return `readonly ${ts(arr[1]!)}[]`;
      const opt = /^TSV_Option<(.*)>$/.exec(n);
      if (opt) return `${ts(opt[1]!)} | undefined`;
      return tr.typeNames.get(n) ?? n.replace(/^TSV_F\d+_\w+?\./, "");
    };
    return ts(name);
  };
  const m = e.message;

  if (/index out of range/.test(m)) return "index may be out of range";
  if (/TSV_value/.test(m)) return "value may be `undefined` here";
  if (/subset type constraint|subset constraints/.test(m)) return `value may be outside ${typeName(m)}`;
  if (/precondition/.test(m)) {
    if (hints.length) return [...new Set(hints)].join("; ");
    return `precondition of the called function may not hold${see}`;
  }
  if (/postcondition/.test(m)) return `postcondition (ensures) may not hold${see}`;
  if (/assertion might not hold/.test(m)) {
    if (ts.isThrowStatement(node)) return "this `throw` may be reachable; prove it can't happen (e.g. with requires)";
    if (ts.isBlock(node) && ts.isFunctionDeclaration(node.parent)) {
      return "the function may end without returning a value";
    }
    return "assertion may not hold";
  }
  if (/prove termination|decreases (clause|expression)/.test(m)) {
    return "may never end: each step must bring a measure closer to 0; state it with `decreases(...)`";
  }
  // Dafny: "this invariant could not be proved to be maintained by the loop",
  // "this loop invariant could not be proved on entry".
  if (/invariant/.test(m)) {
    if (/maintained/.test(m)) return "loop invariant may not be kept: it may hold before an iteration but not after it";
    if (/on entry/.test(m)) return "loop invariant may not hold when the loop starts";
    return "loop invariant may not hold";
  }
  return m + see;
}
