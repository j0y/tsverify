// Lint for files not marked `// @tsverify` (those are proved instead): makes sure no number gets into
// an `Int<Lo, Hi>` unchecked. With `tsc` passing, the only ways a wrong value
// could get in are a cast (`x as Percent`) and an `any` value, so:
// - a cast to an Int type must be checkable here: a constant in range, an Int
//   of a narrower range, or an array literal of those. Anything else must go
//   through `Percent.from(x)`, which `tsc` forces the caller to check.
// - an `any` value must not flow into a place that expects an Int type.
// - `Int<Lo, Hi>` and `intRange(lo, hi)` bounds must be safe integer literals.
// - TypeScript's other unsound spots must not produce an Int: casts to
//   `never`, return-only generics (`get<Percent>()`), user type guards and
//   overload or `declare` signatures claiming Ints, `!` and unchecked indexing
//   (which can yield `undefined`), mutable Int arrays aliased as `number[]`,
//   and `@ts-ignore`-style comments.

import { dirname, resolve } from "node:path";
import ts from "typescript";
import { COMPILER_OPTIONS, type Diagnostic } from "./verify.ts";

const LIB_MODULE = "tsverify";

/**
 * Lints files that are not verified. With `typecheck`, also reports `tsc`'s
 * own errors (with the project's tsconfig), which the lint relies on.
 */
export function lintFiles(paths: string[], opts: { typecheck?: boolean } = {}): Diagnostic[] {
  const files = paths.map((p) => resolve(p));
  const program = ts.createProgram(files, projectOptions(files[0]!));
  const out: Diagnostic[] = [];
  files.forEach((file, i) => {
    const sf = program.getSourceFile(file);
    if (!sf) throw new Error(`cannot read ${file}`);
    if (opts.typecheck) {
      for (const d of [...program.getSyntacticDiagnostics(sf), ...program.getSemanticDiagnostics(sf)]) {
        const p = sf.getLineAndCharacterOfPosition(d.start ?? 0);
        out.push({
          file: paths[i]!,
          line: p.line + 1,
          col: p.character + 1,
          message: ts.flattenDiagnosticMessageText(d.messageText, "\n"),
          source: "typescript",
        });
      }
    }
    out.push(...new Linter(program, sf, paths[i]!).run());
  });
  return out;
}

/** The project's tsconfig.json options if there is one, so types resolve as in the project. */
function projectOptions(file: string): ts.CompilerOptions {
  const config = ts.findConfigFile(dirname(file), ts.sys.fileExists);
  if (!config) return COMPILER_OPTIONS;
  const read = ts.readConfigFile(config, ts.sys.readFile);
  if (read.error) return COMPILER_OPTIONS;
  return { ...ts.parseJsonConfigFileContent(read.config, ts.sys, dirname(config)).options, noEmit: true };
}

type Bounds = [number, number];

class Linter {
  private readonly checker: ts.TypeChecker;
  private readonly lib: ts.SourceFile | undefined;
  private readonly out: Diagnostic[] = [];
  private readonly sf: ts.SourceFile;
  private readonly path: string;

  constructor(program: ts.Program, sf: ts.SourceFile, path: string) {
    this.sf = sf;
    this.path = path;
    this.checker = program.getTypeChecker();
    const resolved = ts.resolveModuleName(LIB_MODULE, sf.fileName, program.getCompilerOptions(), ts.sys);
    const libFile = resolved.resolvedModule?.resolvedFileName;
    this.lib = libFile ? program.getSourceFile(libFile) : undefined;
  }

  run(): Diagnostic[] {
    if (!this.lib) return []; // tsverify isn't imported anywhere it could be resolved
    this.checkSuppressions();
    const visit = (node: ts.Node) => {
      this.check(node);
      ts.forEachChild(node, visit);
    };
    visit(this.sf);
    return this.out.sort((a, b) => a.line - b.line || a.col - b.col);
  }

  private report(node: ts.Node, message: string): void {
    const p = this.sf.getLineAndCharacterOfPosition(node.getStart(this.sf));
    this.out.push({ file: this.path, line: p.line + 1, col: p.character + 1, message, source: "lint" });
  }

  private checkSuppressions(): void {
    const re = /^\s*(\/\/|\/\*|\*).*@ts-(ignore|expect-error|nocheck)/;
    this.sf.text.split("\n").forEach((line, i) => {
      const m = re.exec(line);
      if (!m) return;
      const col = line.indexOf("@ts-");
      this.out.push({
        file: this.path,
        line: i + 1,
        col: col + 1,
        message: `@ts-${m[2]} can hide a type error that lets a non-integer into an Int; fix the error instead`,
        source: "lint",
      });
    });
  }

  private check(node: ts.Node): void {
    this.checkUnsound(node);
    if (ts.isAsExpression(node) || ts.isTypeAssertionExpression(node)) {
      const target = this.checker.getTypeFromTypeNode(node.type);
      const problem = this.castProblem(node.expression, target);
      if (problem) this.report(node, problem);
      return;
    }
    if (ts.isTypeReferenceNode(node) && this.isLibSymbol(node.typeName, "Int")) {
      const args = node.typeArguments ?? [];
      const bounds = args.map((a) => (ts.isLiteralTypeNode(a) ? this.constValue(a.literal) : undefined));
      const problem = this.boundsProblem(bounds);
      if (problem) this.report(node, `Int<Lo, Hi>: ${problem}`);
      return;
    }
    if (ts.isCallExpression(node) && this.isLibSymbol(node.expression, "intRange")) {
      const problem = this.boundsProblem(node.arguments.map((a) => this.constValue(a)));
      if (problem) this.report(node, `intRange(lo, hi): ${problem}`);
      return;
    }
    if (ts.isExpression(node) && this.isAny(this.checker.getTypeAtLocation(node))) {
      if (ts.isAsExpression(node.parent) || ts.isTypeAssertionExpression(node.parent)) return; // the cast is checked
      const expected = this.checker.getContextualType(node);
      if (expected && this.containsInt(expected)) {
        this.report(
          node,
          `an \`any\` value is used as ${this.show(expected)}; nothing checks its range. Use ${this.fromHint(expected)}`,
        );
      }
    }
  }

  private boundsProblem(bounds: (number | undefined)[]): string | undefined {
    const [lo, hi] = bounds;
    if (bounds.length !== 2 || lo === undefined || hi === undefined) return "bounds must be integer literals";
    if (!Number.isSafeInteger(lo) || !Number.isSafeInteger(hi)) return "bounds must be safe integers";
    if (lo > hi) return `empty range: ${lo} > ${hi}`;
    return undefined;
  }

  /** Why `expr as target` can't be trusted, or undefined if it is checked. */
  private castProblem(expr: ts.Expression, target: ts.Type): string | undefined {
    const source = this.checker.getTypeAtLocation(expr);
    if (target.flags & ts.TypeFlags.Never && !(source.flags & ts.TypeFlags.Never)) {
      return "a cast to `never` makes the value usable as any type, Int types included";
    }
    const alias = this.mutableAliasProblem(source, target);
    if (alias) return alias;
    if (!this.containsInt(target)) return undefined;
    if (this.isAny(source)) return `cast of an \`any\` value to ${this.show(target)}; use ${this.fromHint(target)}`;
    if (this.checker.isTypeAssignableTo(source, target)) return undefined; // widening: no new claim

    const bounds = this.intBounds(this.withoutNullish(target));
    if (bounds) {
      const [lo, hi] = bounds;
      const v = this.constValue(expr);
      if (v !== undefined) {
        if (!Number.isInteger(v)) return `${v} is not an integer, so it can't be ${this.show(target)}`;
        if (v < lo || v > hi) return `${v} is outside ${this.show(target)}`;
        return undefined;
      }
      const from = this.intBounds(source);
      if (from && lo <= from[0] && from[1] <= hi) return undefined; // narrower Int: in range by its type
      const why = from ? `its type allows ${from[0]}..${from[1]}` : "it is not a constant";
      return `can't check this cast to ${this.show(target)} (${why}); use ${this.fromHint(target)} and handle \`undefined\`, or mark the file \`// @tsverify\` to prove it`;
    }

    if (this.checker.isTupleType(target)) {
      let e = expr;
      while (ts.isParenthesizedExpression(e)) e = e.expression;
      const slots = this.checker.getTypeArguments(target as ts.TypeReference);
      if (!ts.isArrayLiteralExpression(e) || e.elements.length !== slots.length) {
        return `can't check this cast to ${this.show(target)}; cast each element of a tuple literal instead`;
      }
      for (const [k, el] of e.elements.entries()) {
        if (ts.isSpreadElement(el)) return "can't check a spread in a cast tuple literal";
        const problem = this.castProblem(el, slots[k]!);
        if (problem) return `element ${el.getText(this.sf)}: ${problem}`;
      }
      return undefined;
    }
    const element = this.elementType(target);
    if (element) {
      let e = expr;
      while (ts.isParenthesizedExpression(e)) e = e.expression;
      if (!ts.isArrayLiteralExpression(e)) {
        return `can't check this cast to ${this.show(target)}; cast each element of an array literal instead`;
      }
      for (const el of e.elements) {
        if (ts.isSpreadElement(el)) return "can't check a spread in a cast array literal";
        const problem = this.castProblem(el, element);
        if (problem) return `element ${el.getText(this.sf)}: ${problem}`;
      }
      return undefined;
    }
    return `can't check a cast to ${this.show(target)}, which contains Int types; build the value from checked parts`;
  }

  /** TypeScript's unsound spots, where a wrong value gets an Int type without a cast. */
  private checkUnsound(node: ts.Node): void {
    // `!` on `Percent | undefined`: claims a value is there without checking.
    if (ts.isNonNullExpression(node)) {
      const t = this.checker.getTypeAtLocation(node.expression);
      if (this.containsInt(t) && this.hasNullish(t)) {
        this.report(node, "`!` claims this Int is not undefined without checking; use `if (x !== undefined)`");
      }
    }
    // xs[i] on an Int array is typed as the element even when i is out of range.
    if (ts.isElementAccessExpression(node)) {
      const arr = this.checker.getTypeAtLocation(node.expression);
      const t = this.checker.getTypeAtLocation(node);
      if (this.elementType(arr) && this.containsInt(t) && !this.hasNullish(t) && !this.isAssignTarget(node)) {
        this.report(node, "indexing an Int array may read `undefined` (index out of range); use `xs.at(i)` and handle `undefined`, or enable noUncheckedIndexedAccess");
      }
    }
    // A generic whose type parameter only appears in the result is a cast in disguise.
    if (ts.isCallExpression(node) || ts.isNewExpression(node)) {
      const sig = this.checker.getResolvedSignature(node);
      const decl = sig?.declaration;
      if (sig && decl && !ts.isJSDocSignature(decl) && decl.getSourceFile() !== this.lib && decl.typeParameters && decl.type) {
        const params = decl.parameters.map((p) => p.type).filter((t): t is ts.TypeNode => !!t);
        const returnOnly = decl.typeParameters.filter(
          (tp) => this.mentions(decl.type!, tp.name.text) && !params.some((p) => this.mentions(p, tp.name.text)),
        );
        if (returnOnly.length && this.containsInt(sig.getReturnType())) {
          this.report(node, `\`${returnOnly.map((t) => t.name.text).join(", ")}\` only appears in the result, so this call can return any value as ${this.show(sig.getReturnType())}; nothing checks it`);
        }
      }
    }
    // Signatures with no checked body: user type guards, overloads, `declare`.
    if (ts.isFunctionLike(node) && node.type) {
      if (ts.isTypePredicateNode(node.type) && node.type.type) {
        const t = this.checker.getTypeFromTypeNode(node.type.type);
        if (this.containsInt(t)) {
          this.report(node.type, `a user type guard can claim any value is ${this.show(t)}; use ${this.fromHint(t).replace(".from(", ".is(")}`);
        }
      } else if (!("body" in node && node.body) && !ts.isFunctionTypeNode(node) && !ts.isCallSignatureDeclaration(node) &&
                 !ts.isMethodSignature(node) && !ts.isConstructorTypeNode(node)) {
        const t = this.checker.getTypeFromTypeNode(node.type);
        if (this.containsInt(t)) {
          const what = this.isAmbient(node) ? "a `declare`d function" : "an overload signature";
          this.report(node, `${what} claims to return ${this.show(t)}, but no body is checked against it`);
        }
      }
    }
    if (ts.isVariableDeclaration(node) && node.type && this.isAmbient(node)) {
      const t = this.checker.getTypeFromTypeNode(node.type);
      if (this.containsInt(t)) this.report(node, `a \`declare\`d value claims to be ${this.show(t)}; nothing checks it`);
    }
    // Percent[] seen as number[] lets other code push non-integers into it.
    if (ts.isExpression(node) && !ts.isAsExpression(node.parent)) {
      const expected = this.checker.getContextualType(node);
      if (expected) {
        const problem = this.mutableAliasProblem(this.checker.getTypeAtLocation(node), expected);
        if (problem) this.report(node, problem);
      }
    }
  }

  private mutableAliasProblem(source: ts.Type, target: ts.Type): string | undefined {
    const se = this.elementType(source);
    const te = this.elementType(target);
    if (!se || !te || !this.isMutableArray(source) || !this.isMutableArray(target)) return undefined;
    if (!this.containsInt(se) || this.checker.isTypeAssignableTo(te, se)) return undefined;
    return `a mutable ${this.show(source)} used as ${this.checker.typeToString(target)} lets other code store non-Ints in it; use \`readonly\` arrays`;
  }

  private isMutableArray(t: ts.Type): boolean {
    return this.checker.isArrayType(t) && (t as ts.TypeReference).target.symbol?.name === "Array";
  }

  private hasNullish(t: ts.Type): boolean {
    return t.isUnion() && t.types.some((x) => x.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null));
  }

  private isAssignTarget(e: ts.Expression): boolean {
    const p = e.parent;
    return ts.isBinaryExpression(p) && p.left === e && p.operatorToken.kind >= ts.SyntaxKind.FirstAssignment &&
      p.operatorToken.kind <= ts.SyntaxKind.LastAssignment;
  }

  private isAmbient(node: ts.Node): boolean {
    for (let n: ts.Node | undefined = node; n; n = n.parent) {
      if (ts.canHaveModifiers(n) && ts.getModifiers(n)?.some((m) => m.kind === ts.SyntaxKind.DeclareKeyword)) return true;
    }
    return this.sf.isDeclarationFile;
  }

  /** Does the type node mention the type parameter `name`? */
  private mentions(t: ts.Node, name: string): boolean {
    if (ts.isTypeReferenceNode(t) && ts.isIdentifier(t.typeName) && t.typeName.text === name) return true;
    return ts.forEachChild(t, (c) => this.mentions(c, name) || undefined) ?? false;
  }

  // ---- constants --------------------------------------------------------

  /**
   * The value of a compile-time constant: numeric literals, unary +/-, + - *,
   * and `const` names bound to constants (through casts, which don't change
   * the value). Read from the syntax, not from literal types, which a cast
   * can fake (`n as 5`).
   */
  private constValue(e: ts.Node, depth = 0): number | undefined {
    if (depth > 50) return undefined;
    const sub = (x: ts.Node) => this.constValue(x, depth + 1);
    if (ts.isNumericLiteral(e)) return Number(e.text);
    if (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isSatisfiesExpression(e)) return sub(e.expression);
    if (ts.isPrefixUnaryExpression(e)) {
      const v = sub(e.operand);
      if (v === undefined) return undefined;
      if (e.operator === ts.SyntaxKind.MinusToken) return -v;
      if (e.operator === ts.SyntaxKind.PlusToken) return v;
      return undefined;
    }
    if (ts.isBinaryExpression(e)) {
      const l = sub(e.left);
      const r = sub(e.right);
      if (l === undefined || r === undefined) return undefined;
      const op = e.operatorToken.kind;
      if (op === ts.SyntaxKind.PlusToken) return l + r;
      if (op === ts.SyntaxKind.MinusToken) return l - r;
      if (op === ts.SyntaxKind.AsteriskToken) return l * r;
      return undefined;
    }
    if (ts.isIdentifier(e)) {
      let sym = this.checker.getSymbolAtLocation(e);
      if (sym && sym.flags & ts.SymbolFlags.Alias) sym = this.checker.getAliasedSymbol(sym);
      const d = sym?.valueDeclaration;
      if (!d || !ts.isVariableDeclaration(d) || !d.initializer) return undefined;
      const list = d.parent;
      if (!ts.isVariableDeclarationList(list) || !(list.flags & ts.NodeFlags.Const)) return undefined;
      return sub(d.initializer);
    }
    return undefined;
  }

  // ---- types ------------------------------------------------------------

  private isAny(t: ts.Type): boolean {
    return (t.flags & ts.TypeFlags.Any) !== 0;
  }

  private isLibSymbol(e: ts.Node, name: string): boolean {
    let sym = this.checker.getSymbolAtLocation(e);
    if (sym && sym.flags & ts.SymbolFlags.Alias) sym = this.checker.getAliasedSymbol(sym);
    return !!sym && sym.name === name && !!sym.declarations?.some((d) => d.getSourceFile() === this.lib);
  }

  /** Lo..Hi of an `Int<Lo, Hi>` type, read from its brand. */
  private intBounds(t: ts.Type): Bounds | undefined {
    if (!t.isIntersection()) return undefined;
    for (const prop of this.checker.getPropertiesOfType(t)) {
      const d = prop.valueDeclaration;
      if (!d || d.getSourceFile() !== this.lib || !ts.isPropertySignature(d)) continue;
      const brand = this.checker.getTypeOfSymbol(prop);
      const parts = brand.isUnion() ? brand.types : [brand];
      const nums = parts.filter((p) => p.isNumberLiteral()).map((p) => (p as ts.NumberLiteralType).value);
      if (parts.some((p) => p.flags & ts.TypeFlags.Number)) return [-Infinity, Infinity]; // Int<number, number>
      if (nums.length === 0) return undefined;
      return [Math.min(...nums), Math.max(...nums)];
    }
    return undefined;
  }

  private withoutNullish(t: ts.Type): ts.Type {
    if (!t.isUnion()) return t;
    const rest = t.types.filter((x) => !(x.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Null)));
    return rest.length === 1 ? rest[0]! : t;
  }

  private elementType(t: ts.Type): ts.Type | undefined {
    if (this.checker.isArrayType(t)) return this.checker.getTypeArguments(t as ts.TypeReference)[0];
    return undefined;
  }

  private containsInt(t: ts.Type, seen = new Set<ts.Type>()): boolean {
    if (seen.has(t)) return false;
    seen.add(t);
    if (this.intBounds(t)) return true;
    if (t.isUnionOrIntersection()) return t.types.some((x) => this.containsInt(x, seen));
    if (this.checker.isArrayType(t) || this.checker.isTupleType(t)) {
      return this.checker.getTypeArguments(t as ts.TypeReference).some((x) => this.containsInt(x, seen));
    }
    if (t.flags & ts.TypeFlags.Object) {
      for (const p of this.checker.getPropertiesOfType(t)) {
        if (this.containsInt(this.checker.getTypeOfSymbol(p), seen)) return true;
      }
      for (const sig of this.checker.getSignaturesOfType(t, ts.SignatureKind.Call)) {
        if (this.containsInt(sig.getReturnType(), seen)) return true;
      }
    }
    return false;
  }

  private show(t: ts.Type): string {
    const s = this.checker.typeToString(t);
    const b = this.intBounds(this.withoutNullish(t));
    return b && !s.startsWith("Int<") ? `${s} (Int<${b[0]}, ${b[1]}>)` : s;
  }

  private fromHint(t: ts.Type): string {
    const name = this.withoutNullish(t).aliasSymbol?.name;
    const b = this.intBounds(this.withoutNullish(t));
    if (!b) return "checked conversions (`X.from(value)`) for each Int";
    return name && name !== "Int" ? `${name}.from(value)` : `intRange(${b[0]}, ${b[1]}).from(value)`;
  }
}
