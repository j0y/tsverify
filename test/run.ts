// Golden tests: every line marked `// expect: <text>` must get a diagnostic
// containing <text>, and no unmarked line may get one.
import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { test } from "node:test";
import { ESLint } from "eslint";
import { arrayOf, Bool, findIndex, indexOf, type Int, isCharBoundary, lastIndexOf, literal, type Nat, Nat as NatRange, optional, record, type SafeInt, SafeInt as SafeIntRange, spec, Str, union } from "tsverify";
import tsverifyEslint from "tsverify/eslint";
import { isVerifiedPath, projectVerifiedFiles, proveFiles } from "../src/check.ts";
import { runPrelude, verifyFile, verifyPrelude } from "../src/verify.ts";
import { first, half, scoreAt, warmest } from "../examples/caller.ts";
import {
  area,
  avg,
  type Cents,
  type Celsius,
  clamp,
  get,
  hottest,
  lastOr,
  type Percent,
  Percent as PercentRange,
  scaled,
  splitEvenly,
  total,
  triangle,
  withTax,
} from "../examples/ok.verified.ts";
import { afterLast, allSmall, anyFree, byPrice, byQtyThenPriceDesc, bySku, descending, cheapest, firstExpensive, firstIfAllNatural, firstMissingOrBig, restock, secondTurn, present, hasDuplicate, isReserved, itemCount, type Line, ordered, prices, shifted, skus, subtotals } from "../examples/callbacks.verified.ts";
import { add as addTodo, completeAll, doneCount, evens, firstOpenTitles, halves, hasTitle, histogram, negatedFirst, open as openTodos, removeAt, type Todo } from "../examples/arrays.verified.ts";
import { baseName, beforeSpace, brackets, column, command, csv, firstWord, greet, initial, isCommand, isoDate, label, noSpaces, parseNat, repeat, secondField, setting, spaces, tagLine, truncate } from "../examples/strings.verified.ts";
import { countDone, firstDone, type Points, splitBill, type Task, total as totalPoints } from "../examples/specs.verified.ts";
import { totalOf } from "../examples/caller.ts";
import { type Action, apply, Event, biggerStep, type Box, faster, isEdit, metres, type Move, nextSlot, nudge, otherUnit, rotate, turnOf, rateLabel, reduce, replayRight, setTo, START, stepRight, toggled, Unit, unitOf, weight } from "../examples/unions.verified.ts";
import { addOne, type Cart, Cart as CartChecker, cartTotal, cityOf, cityOrUnknown, type Customer, discount, EMPTY_CART, firstLongTag, type Item, longerOfFirstTwo, makeItem, otherTags, placeOrName, type Qty, tagCount, withCoupon, zipOf } from "../examples/records.verified.ts";

interface Found {
  line: number;
  message: string;
}

function expectations(file: string): Map<number, string> {
  const out = new Map<number, string>();
  readFileSync(file, "utf8")
    .split("\n")
    .forEach((line, i) => {
      const m = /\/\/ expect: (.*)$/.exec(line);
      if (m) out.set(i + 1, m[1]!.trim());
    });
  return out;
}

function golden(file: string, got: Found[]): void {
  const expected = expectations(file);
  for (const d of got) {
    const want = expected.get(d.line);
    assert.ok(want !== undefined, `unexpected diagnostic at ${file}:${d.line}: ${d.message}`);
    assert.ok(d.message.includes(want), `${file}:${d.line}: got "${d.message}", want "${want}"`);
  }
  for (const [line, want] of expected) {
    assert.ok(got.some((d) => d.line === line), `missing diagnostic at ${file}:${line} ("${want}")`);
  }
}

// ---- the prover -----------------------------------------------------------

test("the prelude (Dafny models of JS operations) is proved", () => {
  verifyPrelude();
});

// The prelude is the model each JS operation is proved against: run it on
// many inputs and compare with what JS computes.
test("the prelude computes what JS computes", () => {
  let seed = 1;
  const rand = (n: number) => ((seed = (seed * 1103515245 + 12345) % 2 ** 31), seed % n);
  const MAX = Number.MAX_SAFE_INTEGER;
  const units = (x: string) => `[${Array.from({ length: x.length }, (_, i) => x.charCodeAt(i)).join(", ")}]`;
  const str = () => Array.from({ length: rand(7) }, () => ["a", "b", "\u{1F600}", "\u00e9"][rand(4)]).join("");
  const cases: { dafny: string; js: string }[] = [];
  const add = (dafny: string, js: string | number | boolean) =>
    cases.push({ dafny, js: typeof js === "string" ? js : String(js) });

  const ints = [0, -0, 1, -1, 9, -9, 10, -10, 99, 100, MAX, -MAX, 2 ** 52, -(2 ** 52), 123456789012345];
  for (let i = 0; i < 60; i++) ints.push(rand(2) ? rand(2 ** 31) * rand(2 ** 22) : -rand(2 ** 31));
  for (const n of ints) add(`TSV_IntStr(${Object.is(n, -0) ? 0 : n})`, units(`${n}`));
  add("TSV_BoolStr(true)", units(`${true}`));
  add("TSV_BoolStr(false)", units(`${false}`));

  // Math.floor(a / b) rounds the float quotient first: probe where that could cross an integer.
  const divs: [number, number][] = [[MAX, 1], [MAX, 2], [MAX, MAX], [-MAX, 3], [-1, 2], [-7, 2], [7, 2], [0, 5]];
  for (const b of [2 ** 52, 2 ** 52 - 1, 2 ** 51 + 1, 3, 2 ** 26 + 1]) {
    for (const k of [1, 2, 3]) {
      const a = k * b - 1;
      if (Math.abs(a) <= MAX) divs.push([a, b], [-a, b]);
    }
  }
  for (let i = 0; i < 60; i++) divs.push([rand(2 ** 31) * rand(2 ** 22) - 2 ** 51, 1 + rand(2 ** 30)]);
  for (const [a, b] of divs) {
    add(`TSV_FloorDiv(${a}, ${b})`, Math.floor(a / b));
    if (a >= 0) add(`TSV_Mod(${a}, ${b})`, a % b);
    if (a % b === 0) add(`TSV_Div(${a}, ${b})`, a / b);
  }

  for (let i = 0; i < 80; i++) {
    const s = str();
    const t = rand(3) ? str().slice(0, rand(3)) : s.slice(rand(s.length + 1));
    add(`TSV_IndexOf(${units(s)}, ${units(t)}, 0)`, s.indexOf(t));
    // tsverify's indexOf / lastIndexOf, with \`undefined\` shown as -1.
    const opt = (d: string) => `(var r := ${d}; if r.TSV_Some? then r.TSV_value else -1)`;
    const from = rand(s.length + 1);
    add(opt(`TSV_IndexOfOpt(${units(s)}, ${units(t)}, ${from})`), indexOf(s, t, from) ?? -1);
    add(opt(`TSV_LastIndexOfOpt(${units(s)}, ${units(t)})`), lastIndexOf(s, t) ?? -1);
    for (let k = 0; k <= s.length; k++) add(`!TSV_SplitsPair(${units(s)}, ${k})`, isCharBoundary(s, k));
    add(`TSV_StartsWith(${units(s)}, ${units(t)})`, s.startsWith(t));
    add(`TSV_EndsWith(${units(s)}, ${units(t)})`, s.endsWith(t));
    add(`TSV_Concat(${units(s)}, ${units(t)})`, units(s + t));
    const j = rand(s.length + 1);
    const k = j + rand(s.length - j + 1);
    add(`TSV_Slice(${units(s)}, ${j}, ${k})`, units(s.slice(j, k)));
    // padStart / padEnd, including targets below the length and an empty fill.
    const fill = rand(4) ? str().slice(0, rand(4)) : "";
    const n = rand(s.length + 8) - 2;
    add(`TSV_PadStart(${units(s)}, ${n}, ${units(fill)})`, units(s.padStart(n, fill)));
    add(`TSV_PadEnd(${units(s)}, ${n}, ${units(fill)})`, units(s.padEnd(n, fill)));
    const parts = Array.from({ length: rand(5) }, () => str().slice(0, rand(5)));
    add(`TSV_Join([${parts.map(units).join(", ")}], ${units(t)})`, units(parts.join(t)));
    add(`TSV_Join(seq(3, i requires 0 <= i < 3 => TSV_IntStr([${n}, -${j}, ${k}][i])), [44])`, units([n, -j, k].join()));
    if (s.length > 0) {
      const at = rand(s.length);
      add(`TSV_At(${units(s)}, ${at})`, units(s[at]!));
      add(`TSV_CodeAt(${units(s)}, ${at})`, s.charCodeAt(at));
    }
  }

  for (let i = 0; i < 40; i++) {
    const xs = Array.from({ length: rand(6) }, () => rand(100) - 50);
    const ys = Array.from({ length: rand(4) }, () => rand(100));
    const seq = (a: number[]) => `[${a.join(", ")}]`;
    add(`TSV_Append<int>(${seq(xs)}, ${seq(ys)})`, seq([...xs, ...ys]));
    const j = rand(xs.length + 1);
    const k = j + rand(xs.length - j + 1);
    add(`TSV_ArrSlice<int>(${seq(xs)}, ${j}, ${k})`, seq(xs.slice(j, k)));
    if (xs.length > 0) {
      const at = rand(xs.length);
      const copy = [...xs];
      copy[at] = 7;
      add(`TSV_Set<int>(${seq(xs)}, ${at}, 7)`, seq(copy));
    }
  }

  // Callbacks: the model's filter/find/some/every/reduce against JS's, with
  // the callback `x > t` (and `acc * 3 + x` for reduce, small enough to stay exact).
  for (let c = 0; c < 40; c++) {
    const xs = Array.from({ length: rand(6) }, () => rand(20) - 10);
    const t = rand(20) - 10;
    const lit = `[${xs.join(", ")}]`;
    const p = `(i: int) requires 0 <= i < ${xs.length} => ${lit}[i] > ${t}`;
    add(`TSV_FilterIdx<int>(${lit}, ${p}, ${xs.length})`, `[${xs.flatMap((x, i) => (x > t ? [i] : [])).join(", ")}]`);
    add(`TSV_AnyOf<int>(${lit}, ${p})`, xs.some((x) => x > t));
    add(`TSV_AllOf<int>(${lit}, ${p})`, xs.every((x) => x > t));
    const opt = (d: string) => `(var r := ${d}; if r.TSV_Some? then r.TSV_value else -1)`;
    add(opt(`TSV_FindIndex<int>(${lit}, ${p})`), findIndex(xs, (x) => x > t) ?? -1);
    // toSorted by tens, so equal keys are common and only stability decides their order.
    const ys = Array.from({ length: rand(9) }, () => rand(60));
    add(`TSV_SortBy<int>([${ys.join(", ")}], (a: int, b: int) => a / 10 - b / 10)`, `[${ys.toSorted((a, b) => Math.floor(a / 10) - Math.floor(b / 10)).join(", ")}]`);
    add(`TSV_SortBy<int>([${ys.join(", ")}], (a: int, b: int) => b - a)`, `[${ys.toSorted((a, b) => b - a).join(", ")}]`);
    // A value that is often in the array, so both outcomes are covered.
    const v = xs.length && rand(2) ? xs[rand(xs.length)]! : t;
    const from = rand(xs.length + 1);
    add(opt(`TSV_ArrIndexOf<int>(${lit}, ${v}, ${from})`), indexOf(xs, v, from) ?? -1);
    add(opt(`TSV_ArrLastIndexOf<int>(${lit}, ${v})`), lastIndexOf(xs, v) ?? -1);
    const found = xs.find((x) => x > t);
    add(`(var r := TSV_Find<int>(${lit}, ${p}); if r.TSV_Some? then r.TSV_value else 999)`, found ?? 999);
    const f = `(acc: int, i: int) requires 0 <= i < ${xs.length} => acc * 3 + ${lit}[i]`;
    add(`TSV_Reduce<int, int>(${lit}, ${f}, ${t})`, xs.reduce((acc, x) => acc * 3 + x, t));
  }

  const out = runPrelude(cases.map((c) => `print ${c.dafny}, "\\n";`).join("\n")).trim().split("\n");
  assert.equal(out.length, cases.length);
  cases.forEach((c, i) => assert.equal(out[i], c.js, `${c.dafny}: the model gives ${out[i]}, JS gives ${c.js}`));
});

for (const file of ["examples/ok.verified.ts", "examples/records.verified.ts", "examples/unions.verified.ts", "examples/shop.verified.ts", "examples/strings.verified.ts", "examples/arrays.verified.ts", "examples/callbacks.verified.ts", "examples/bad.verified.ts", "examples/subset.verified.ts", "examples/specs.verified.ts", "examples/specs-bad.verified.ts", "examples/specs-subset.verified.ts"]) {
  test(`prove ${file}`, () => golden(file, verifyFile(file).diagnostics));
}

test("proving a file proves the verified files it imports", () => {
  const r = proveFiles(["examples/shop.verified.ts"]);
  assert.deepEqual(r.diagnostics, []);
  assert.deepEqual(r.proved, ["examples/shop.verified.ts", "examples/records.verified.ts", "examples/unions.verified.ts"]);
});

test("project files are found through tsconfig references, as in Vite's layout", () => {
  const dir = mkdtempSync(join(tmpdir(), "tsverify-refs-"));
  try {
    mkdirSync(join(dir, "src"));
    mkdirSync(join(dir, "node_modules", "dep"), { recursive: true });
    writeFileSync(join(dir, "tsconfig.json"), JSON.stringify({ files: [], references: [{ path: "./tsconfig.app.json" }, { path: "./tsconfig.node.json" }] }));
    writeFileSync(join(dir, "tsconfig.app.json"), JSON.stringify({ compilerOptions: { composite: true }, include: ["src"] }));
    writeFileSync(join(dir, "tsconfig.node.json"), JSON.stringify({ compilerOptions: { composite: true }, include: ["vite.config.ts", "node_modules/dep"] }));
    for (const f of ["src/cart.verified.ts", "src/App.ts", "vite.config.ts", "node_modules/dep/x.verified.ts"]) writeFileSync(join(dir, f), "export {};\n");
    const cwd = process.cwd();
    process.chdir(dir);
    try {
      assert.deepEqual(projectVerifiedFiles(dir), [join("src", "cart.verified.ts")]);
    } finally {
      process.chdir(cwd);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("verified files may not import each other in a cycle", () => {
  const got = verifyFile("examples/cycle-a.verified.ts").diagnostics;
  assert.deepEqual(
    got.map((d) => [d.file, d.line, d.message]),
    [["examples/cycle-b.verified.ts", 3, "verified files may not import each other in a cycle"]],
  );
});

test("tsc rejects unchecked Ints", () => {
  const file = "examples/tsc-errors/unchecked.ts";
  const got = verifyFile(file).diagnostics;
  assert.ok(got.every((d) => d.source === "typescript"));
  golden(file, got);
});

test("the README's verified example is proved", () => {
  const readme = readFileSync("README.md", "utf8");
  const code = /\/\/ grades\.verified\.ts: proved\n([\s\S]*?)```/.exec(readme)?.[1];
  assert.ok(code, "README example not found");
  const file = "examples/tsc-errors/readme.verified.ts"; // outside the tsconfig project
  writeFileSync(file, code);
  try {
    assert.deepEqual(verifyFile(file).diagnostics, []);
  } finally {
    rmSync(file);
  }
});

test("only *.verified.ts files are proved", () => {
  assert.equal(isVerifiedPath("src/grades.verified.ts"), true);
  assert.equal(isVerifiedPath("src/grades.verified.mts"), true);
  assert.equal(isVerifiedPath("src/grades.ts"), false);
  assert.equal(isVerifiedPath("src/verified.ts"), false);
  assert.throws(() => proveFiles(["examples/caller.ts"]), /only \*\.verified\.ts files are proved/);
});

// ---- the recommended lint rules, run by ESLint with eslint.config.js -------

const eslint = new ESLint();

async function lint(file: string): Promise<Found[]> {
  const [result] = await eslint.lintFiles([file]);
  return result!.messages.map((m) => ({ line: m.line, message: `${m.ruleId ?? "parse"}: ${m.message}` }));
}

test("lint accepts examples/caller.ts", async () => {
  assert.deepEqual(await lint("examples/caller.ts"), []);
});

test("lint rejects every unchecked way into an Int in examples/caller-bad.ts", async () => {
  golden("examples/caller-bad.ts", await lint("examples/caller-bad.ts"));
});

test("lint skips *.verified.ts files, whose casts and indexes are proved", async () => {
  assert.deepEqual(await lint("examples/ok.verified.ts"), []);
  const config = (await eslint.calculateConfigForFile("examples/ok.verified.ts")) as { rules?: Record<string, unknown> };
  assert.equal(config.rules?.["@typescript-eslint/no-unsafe-type-assertion"], undefined);
  assert.equal(tsverifyEslint.verifiedFiles[0], "**/*.verified.ts");
});

// ---- runtime ----------------------------------------------------------------

test("verified code runs as plain TypeScript", () => {
  assert.equal(avg(99 as Percent, 100 as Percent), 99);
  const ps = [10, 20, 30] as unknown as Percent[];
  assert.equal(get(ps, 2 as Nat), 30);
  assert.equal(get(ps, 3 as Nat), undefined);
  assert.equal(clamp(500 as SafeInt, -10 as Celsius, 40 as Celsius), 40);
  assert.equal(clamp(5 as SafeInt, 40 as Celsius, -10 as Celsius), undefined);
  assert.equal(splitEvenly(-1000 as Cents, 3 as Int<1, 1000>), -334);
  assert.equal(hottest([3, -1, 42, 7] as unknown as Celsius[]), 42);
  assert.equal(hottest([]), undefined);
  assert.equal(total([10_000_000_000, 10_000_000_000] as unknown as Cents[]), 20_000_000_000);
  assert.equal(total(new Array<Cents>(1001).fill(1 as Cents)), undefined);
  assert.equal(lastOr(ps, 99 as Percent), 30);
  assert.equal(lastOr([], 99 as Percent), 99);
  assert.deepEqual([half, warmest, first, scoreAt(2), scoreAt(3)], [80, 0, 10, 30, undefined]);
  assert.deepEqual([area(-50 as Int<-50, 30>, -7 as Int<-7, 20>), area(30 as Int<-50, 30>, 20 as Int<-7, 20>)], [350, 600]);
  assert.deepEqual([scaled(-1_000_000_000 as SafeInt, 1000 as Int<0, 1000>), scaled(1_000_000_001 as SafeInt, 1 as Int<0, 1000>)], [-1e12, undefined]);
  assert.equal(withTax(1000 as Int<0, 1000>, 3 as Int<1, 3>), 3000);
  assert.equal(triangle(1000 as Int<0, 1000>, 100 as Int<0, 100>), 100_000);
});

test("verified records run as plain objects", () => {
  const item = makeItem(7 as Nat, 250 as Item["price"]);
  assert.deepEqual(item, { id: 7, qty: 1, price: 250 });
  const more = addOne(item);
  assert.deepEqual([more.qty, item.qty], [2, 1]); // a copy: the original is untouched
  assert.equal(addOne({ ...item, qty: 1000 as Qty }).qty, 1000);
  const cart: Cart = { items: [item, item], coupon: undefined, locked: false };
  assert.equal(cartTotal(cart), 500);
  assert.equal(cartTotal(withCoupon(cart, 10 as Int<0, 100>)), 450);
  assert.equal(discount(EMPTY_CART), 0);
  assert.equal(withCoupon({ ...cart, locked: true }, 50 as Int<0, 100>).coupon, undefined);
  assert.equal(cartTotal({ ...cart, items: new Array<Item>(11).fill(item) }), undefined);
});

test("a verified reducer runs as plain TypeScript", () => {
  const actions: Action[] = [
    { kind: "inc" },
    { kind: "setStep", step: 10 as Int<1, 10> },
    { kind: "inc" },
    { kind: "dec" },
    { kind: "set", to: 500 as Nat }, // out of range: ignored
    { kind: "inc" },
    { kind: "freeze" },
    { kind: "inc" }, // frozen: ignored
  ];
  const end = actions.reduce(reduce, START);
  assert.deepEqual(end, { count: 11, step: 10, frozen: true });
  assert.equal(reduce(end, { kind: "dec" }), end); // the same object, so React skips a render
  assert.deepEqual(reduce(START, { kind: "set", to: 99 as Nat }).count, 99);
  assert.deepEqual([isEdit({ kind: "inc" }), isEdit({ kind: "set", to: 1 as Nat })], [false, true]);
  assert.deepEqual([weight({ kind: "dec" }), weight({ kind: "set", to: 1 as Nat }), weight({ kind: "freeze" })], [1, 2, 0]);
  assert.deepEqual([setTo(0 as Nat), setTo(5 as Nat)], [{ kind: "dec" }, { kind: "set", to: 5 }]);
  assert.deepEqual(biggerStep({ kind: "setStep", step: 3 as Int<1, 10> }), { kind: "setStep", step: 4 });
});

test("named union variants run as plain objects", () => {
  const box = { x: 999, y: 0, size: 20 } as unknown as Box;
  assert.deepEqual(nudge(box, stepRight()), { x: 1000, y: 0, size: 20 });
  assert.deepEqual(replayRight({ ...box, x: 1000 as Box["x"] }), { x: 1000, y: 0, size: 20 });
  assert.deepEqual([metres("km"), metres("mi")], [1000, 1609]);
  assert.deepEqual([rateLabel("fixed", "km"), rateLabel("metered", "mi")], ["flat", "per mi"]);
  assert.deepEqual([unitOf("km"), unitOf("KM"), unitOf("")], ["km", undefined, undefined]);
  assert.equal(otherUnit("km"), "mi");
  assert.deepEqual([nextSlot(1), nextSlot(5)], [2, 1]);
  assert.deepEqual([rotate(0), rotate(270)], [90, 0]);
  assert.deepEqual([turnOf(180 as Nat), turnOf(45 as Nat)], [180, undefined]);
  assert.equal(toggled({ kind: "fixed", unit: "km", rate: 5 as never }).kind, "metered");
  assert.deepEqual(["km", "mi", "ft", "", 1, null].map((x) => Unit.from(x)), ["km", "mi", undefined, undefined, undefined, undefined]);
  assert.deepEqual(apply(box, { kind: "resize", by: 4 as Int<1, 4> }), { x: 999, y: 0, size: 64 });
  assert.deepEqual(apply(box, { kind: "reset" }), { x: 0, y: 0, size: 1 });
  const m: Move = { kind: "move", dx: 10 as Int<-10, 10>, dy: 0 as Int<-10, 10> };
  assert.equal(faster(m), m);
  assert.deepEqual(faster({ ...m, dx: -3 as Int<-10, 10> }), { kind: "move", dx: -2, dy: 0 });
});

test("verified array building runs as plain TypeScript", () => {
  const t = (id: number, done: boolean) => ({ id, title: `t${id}`, done }) as unknown as Todo;
  const todos = [t(1, false), t(2, true), t(3, false)];
  const more = addTodo(todos, t(4, false));
  assert.deepEqual(more?.map((x) => x.id), [1, 2, 3, 4]);
  assert.equal(todos.length, 3); // the input is untouched
  assert.deepEqual(removeAt(todos, 1 as Nat).map((x) => x.id), [1, 3]);
  assert.equal(removeAt(todos, 5 as Nat), todos);
  assert.deepEqual(openTodos(todos).map((x) => x.id), [1, 3]);
  assert.deepEqual(completeAll(todos).map((x) => x.done), [true, true, true]);
  assert.deepEqual(todos.map((x) => x.done), [false, true, false]);
  assert.deepEqual(histogram([1, 1, 9] as unknown as Int<0, 9>[]), [0, 2, 0, 0, 0, 0, 0, 0, 0, 1]);
  assert.equal(evens(10 as Int<0, 1000>), 5);
  const list = [
    { id: 1, title: "a", done: true },
    { id: 2, title: "b", done: false },
    { id: 3, title: "c", done: false },
  ] as unknown as Todo[];
  assert.deepEqual([hasTitle(list, "b"), hasTitle(list, "z")], [true, false]);
  assert.equal(doneCount(list), 1);
  assert.deepEqual([firstOpenTitles(list, 1 as Int<0, 100>), firstOpenTitles(list, 5 as Int<0, 100>)], [["b"], ["b", "c"]]);
  assert.deepEqual([halves(7 as Int<0, 100>), halves(100 as Int<0, 100>)], [[3, 4], [50, 50]]);
  assert.deepEqual([negatedFirst([4, 2] as unknown as Int<1, 9>[]), negatedFirst([])], [-4, undefined]);
});

test("code with spec functions in its contracts runs as plain TypeScript", () => {
  const pts = (...xs: number[]) => xs as unknown as Points[];
  const tasks = [false, true, true].map((done) => ({ done, points: 1 })) as unknown as Task[];
  assert.deepEqual([totalPoints(pts(1, 2, 1000)), totalPoints([]), totalPoints(Array(1001).fill(1))], [1003, 0, undefined]);
  assert.deepEqual([countDone(tasks), firstDone(tasks), firstDone(tasks.slice(0, 1))], [2, 1, undefined]);
  assert.deepEqual(splitBill(100 as Points, 3 as Int<1, 100>), [34, 33, 33]);
  assert.deepEqual(splitBill(2 as Points, 4 as Int<1, 100>), [1, 1, 0, 0]);
});

test("JS never runs a spec function, so it can't overflow the stack", () => {
  let runs = 0;
  const endless = spec((n: number): number => (runs++, endless(n)));
  endless(1);
  assert.equal(runs, 0);
});

test("verified callbacks run as plain TypeScript", () => {
  const l = (sku: string, qty: number, price: number) => ({ sku, qty, price }) as unknown as Line;
  const lines = [l("a", 2, 300), l("b", 0, 0), l("c", 99, 50)];
  assert.deepEqual(prices(lines), [300, 0, 50]);
  assert.deepEqual(subtotals(lines), [600, 0, 4950]);
  assert.deepEqual(ordered(lines).map((x) => x.sku), ["a", "c"]);
  assert.equal(anyFree(lines), true);
  assert.equal(allSmall(lines, 300 as never), true);
  assert.equal(allSmall(lines, 299 as never), false);
  assert.equal(bySku(lines, "c")?.qty, 99);
  assert.equal(bySku(lines, "z"), undefined);
  assert.equal(itemCount(lines), 101);
  assert.equal(itemCount(Array.from({ length: 200 }, () => l("x", 100, 1))), 10_000); // capped
  assert.deepEqual(shifted([1, 2, 3] as never, 5 as never), [6, 2, 8]);
  assert.equal(isReserved("root"), true);
  assert.equal(isReserved("bob"), false);
  assert.equal(cheapest(lines), 0);
  assert.equal(cheapest([]), undefined);
  assert.deepEqual(skus([l("", 1, 1), l("q", 1, 1)]), ["q"]);
  assert.equal(hasDuplicate([1, 2, 1] as never), true);
  assert.equal(hasDuplicate([1, 2, 3] as never), false);
  assert.equal(firstIfAllNatural([3, 4] as never), 3);
  assert.equal(firstIfAllNatural([3, -4] as never), undefined);
  assert.deepEqual(present([undefined, 5, undefined, 2] as never), [5, 2]);
  assert.equal(firstMissingOrBig([undefined, 5] as never), undefined);
  assert.equal(firstMissingOrBig([1, 5] as never), 5);
  const stock = [l("a", 1, 500), l("b", 2, 2000)];
  assert.deepEqual(restock(stock, "b", 9 as Int<0, 100>), [stock[0], { sku: "b", qty: 9, price: 2000 }]);
  assert.equal(restock(stock, "c", 9 as Int<0, 100>), stock);
  assert.deepEqual([firstExpensive(stock), firstExpensive(stock.slice(0, 1))], [1, undefined]);
  assert.deepEqual([secondTurn(["x", "y", "x"], "x"), secondTurn(["x", "y"], "x"), secondTurn([], "x")], [2, undefined, undefined]);
  assert.deepEqual(afterLast([1, 2, 1, 3] as Nat[], 1 as Nat), [3]);
  assert.deepEqual(afterLast([2, 3] as Nat[], 1 as Nat), [2, 3]);
  const mixed = [l("a", 2, 300), l("b", 1, 900), l("c", 2, 100), l("d", 1, 900)];
  assert.deepEqual(byPrice(mixed).map((x) => x.sku), ["c", "a", "b", "d"]); // b and d tie: kept in order
  assert.deepEqual(byQtyThenPriceDesc(mixed).map((x) => x.sku), ["b", "d", "a", "c"]);
  assert.deepEqual(mixed.map((x) => x.sku), ["a", "b", "c", "d"]); // a copy: the input is unchanged
  assert.deepEqual(descending([10, 9, 1, 10] as Nat[]), [10, 10, 9, 1]);
});

test("optional chains run as plain TypeScript", () => {
  const full: Customer = { name: "A", address: { city: "Oslo", zip: "0150" }, tags: ["vip", "north"] };
  const bare: Customer = { name: "B", address: undefined, tags: undefined };
  assert.deepEqual([cityOf(full), cityOf(bare), cityOf(undefined)], ["Oslo", undefined, undefined]);
  assert.deepEqual([cityOrUnknown(full), cityOrUnknown(bare)], ["Oslo", "unknown"]);
  assert.deepEqual([zipOf(full), zipOf(bare), zipOf({ ...full, address: { city: "X", zip: undefined } })], ["0150", undefined, undefined]);
  assert.deepEqual([tagCount(full), tagCount(bare)], [2, 0]);
  assert.deepEqual([firstLongTag(full), firstLongTag(bare)], ["north", undefined]);
  assert.deepEqual([placeOrName(full), placeOrName(bare)], ["Oslo", "B"]);
  assert.deepEqual([longerOfFirstTwo(full), longerOfFirstTwo(bare)], ["north", undefined]);
  assert.deepEqual([otherTags(full), otherTags(bare)], [["north"], []]);
});

test("verified string code runs as plain TypeScript", () => {
  assert.deepEqual(["0", "42", "999999999999999", "007"].map(parseNat), [0, 42, 999999999999999, 7]);
  assert.deepEqual(["", "4 2", "-1", "1e3", "1000000000000000", "\u0661"].map(parseNat), [undefined, undefined, undefined, undefined, undefined, undefined]);
  assert.equal(label(3 as Int<0, 1000>, false), "3 items, done: false");
  assert.equal(greet("Ann"), "Hello, Ann!");
  assert.equal(greet("x".repeat(101)), undefined);
  assert.deepEqual([firstWord("one two"), firstWord("solo"), firstWord(" lead")], ["one", "solo", ""]);
  assert.deepEqual([initial("\u{1F600}x"), initial("ab"), initial("")], ["\u{1F600}", "a", undefined]); // a whole character
  assert.deepEqual([truncate("ab\u{1F600}c", 3 as Nat), truncate("ab\u{1F600}c", 4 as Nat), truncate("abc", 9 as Nat)], ["ab", "ab\u{1F600}", "abc"]);
  assert.deepEqual([brackets("(a(b)"), brackets("\u{1F600}())")], [1, 0]);
  assert.equal(isoDate(7 as Int<1, 9999>, 3 as Int<1, 12>, 14 as Int<1, 31>), "0007-03-14");
  assert.deepEqual([tagLine(["a", "b"]), tagLine([]), tagLine(["x".repeat(31)])], ["a, b", "", undefined]);
  assert.deepEqual([csv([1, -2, 3] as Int<-1000, 1000>[]), csv([])], ["1,-2,3", ""]);
  assert.equal(column("ab"), "|" + "|ab".padEnd(21));
  const pair = "a\u{1F600}b";
  assert.deepEqual([0, 1, 2, 3, 4, -1, 9].map((k) => isCharBoundary(pair, k)), [true, true, false, true, true, true, true]);
  assert.deepEqual([isCommand("/go"), isCommand("/go "), isCommand("go")], [true, false, false]);
  assert.deepEqual(["/start", "/quit", "/other", "hi"].map(command), [1, 2, 3, 0]);
  assert.equal(repeat("ab", 3 as Int<0, 100>), "ababab");
  assert.equal(spaces("a b  c"), 3);
  assert.deepEqual([setting("a=b=c"), setting("ab")], [{ key: "a", value: "b=c" }, undefined]);
  assert.deepEqual(["a/b/c", "c", "a/"].map(baseName), ["c", "c", ""]);
  assert.deepEqual(["a,b,c", "a,b", "a"].map(secondField), ["b", "b", undefined]);
  assert.deepEqual(["one two", "solo"].map(beforeSpace), ["one", "solo"]);
  assert.deepEqual([indexOf("abc", ""), indexOf("abc", "", 3), lastIndexOf("abc", ""), indexOf("abc", "d")], [0, 3, 3, undefined]);
  assert.deepEqual([noSpaces("abc"), noSpaces("a c")], [true, false]);
});

// ---- runtime checkers --------------------------------------------------------

test("checkers return fresh plain copies of valid data", () => {
  const data = { items: [{ id: 1, qty: 2, price: 300, extra: "dropped" }], coupon: 10, locked: false, more: 1 };
  const cart = CartChecker.from(data);
  assert.deepEqual(cart, { items: [{ id: 1, qty: 2, price: 300 }], coupon: 10, locked: false });
  assert.notEqual(cart, data);
  assert.notEqual(cart!.items, data.items);
  assert.notEqual(cart!.items[0], data.items[0]);
  assert.equal(Object.getPrototypeOf(cart), Object.prototype);
  assert.deepEqual(CartChecker.from(JSON.parse('{"items":[],"locked":true}')), { items: [], coupon: undefined, locked: true });
  assert.equal(totalOf(JSON.parse('{"items":[{"id":1,"qty":1,"price":5}],"coupon":null,"locked":false}')), "invalid");
  assert.equal(totalOf({ items: [{ id: 1, qty: 1, price: 5 }], locked: false }), 5);

  class Point {
    x: number;
    y: number;
    constructor(x: number, y: number) {
      this.x = x;
      this.y = y;
    }
  }
  const P = record({ x: NatRange, y: NatRange });
  assert.equal(Object.getPrototypeOf(P.from(new Point(1, 2))), Object.prototype); // own fields: copied as plain data
  assert.deepEqual(P.from(Object.assign(Object.create(null), { x: 1, y: 2 })), { x: 1, y: 2 });
  const Weird = record({ ["__proto__"]: NatRange }); // a computed key makes a real field
  const w = Weird.from(JSON.parse('{"__proto__": 7}'));
  assert.equal(Object.getOwnPropertyDescriptor(w, "__proto__")?.value, 7); // a field, not the prototype
  assert.equal(Object.getPrototypeOf(w), Object.prototype);

  assert.deepEqual(Event.from({ kind: "resize", by: 4, junk: [] }), { kind: "resize", by: 4 });
  assert.deepEqual([Str.from("a"), Bool.from(false), literal("x").from("x")], ["a", false, "x"]);
});

test("checkers reject everything else without throwing or running code", () => {
  const P = record({ x: NatRange, y: optional(NatRange) });
  let ran = 0;
  const getter = { get x() { ran++; throw new Error("getter ran"); }, y: 1 };
  const throwing = new Proxy({}, { getOwnPropertyDescriptor() { throw new Error("trap"); } });
  const throwingArray = new Proxy([1], { getOwnPropertyDescriptor() { throw new Error("trap"); } });
  const bad: unknown[] = [
    undefined, null, 0, "x", true, [], [1, 2], () => 1, Symbol("s"), 10n,
    {}, { x: -1 }, { x: 1.5 }, { x: NaN }, { x: Infinity }, { x: "1" }, { x: 1, y: null }, { x: 2 ** 53 },
    getter, throwing, Object.create({ x: 1 }),
  ];
  for (const b of bad) assert.equal(P.from(b), undefined, `accepted ${String(b)}`);
  assert.equal(ran, 0, "a getter ran");

  const proto = Object.prototype as Record<string, unknown>;
  proto["x"] = 5; // a polluted prototype must not fill in a missing field
  try {
    assert.equal(P.from({ y: 1 }), undefined);
  } finally {
    delete proto["x"];
  }

  const Ns = arrayOf(optional(NatRange));
  assert.deepEqual(Ns.from([1, undefined]), [1, undefined]);
  assert.equal(Ns.from([1, , 2]), undefined); // a hole
  assert.equal(Ns.from(new Array(2 ** 32 - 1)), undefined); // rejected at the first hole, not after 4 billion
  assert.equal(Ns.from(throwingArray), undefined);
  assert.equal(Ns.from({ length: 1, 0: 1 }), undefined); // array-like, not an array

  const E = union(record({ kind: literal("a"), n: NatRange }), record({ kind: literal("b") }));
  for (const b of [{ kind: "c" }, { kind: "a" }, { kind: "a", n: -1 }, { n: 1 }]) assert.equal(E.from(b), undefined);

  // Random values, including cycles and odd objects: never a throw.
  let seed = 7;
  const rand = (n: number) => ((seed = (seed * 1103515245 + 12345) % 2 ** 31), seed % n);
  const value = (d: number): unknown => {
    const k = rand(d > 3 ? 6 : 9);
    if (k === 0) return rand(2) ? rand(1000) : -rand(1000) / 7;
    if (k === 1) return ["", "a", "move"][rand(3)];
    if (k === 2) return [true, false, null, undefined][rand(4)];
    if (k === 3) return { kind: ["a", "b", "move"][rand(3)], n: rand(5), x: rand(3), items: [] };
    if (k === 4) return rand(2) ? throwing : getter;
    if (k === 5) return new Date(0);
    if (k === 6) return Array.from({ length: rand(4) }, () => value(d + 1));
    const o: Record<string, unknown> = { x: value(d + 1), y: value(d + 1), kind: value(d + 1), items: value(d + 1) };
    if (rand(4) === 0) o["self"] = o;
    return o;
  };
  const all = [P, Ns, E, CartChecker, Event, arrayOf(E)];
  for (let i = 0; i < 2000; i++) {
    const v = value(0);
    for (const c of all) c.from(v); // a throw fails the test
  }
  assert.equal(ran, 0, "a getter ran");
});

test("from and is never throw", () => {
  for (const bad of [1.823472, -1, 101, NaN, Infinity, "50", null, undefined, {}]) {
    assert.equal(PercentRange.from(bad), undefined);
    assert.equal(PercentRange.is(bad), false);
  }
  assert.equal(PercentRange.from(0), 0);
  assert.equal(PercentRange.from(100), 100);
  assert.equal(PercentRange.is(-0), true);
});

test("parse reads decimal digits only, never throws", () => {
  assert.deepEqual(["0", "7", "007", "100", "-0"].map((x) => PercentRange.parse(x)), [0, 7, 7, 100, 0]);
  assert.ok(Object.is(PercentRange.parse("-0"), 0), "-0 parses as 0");
  // Each of these is a number to `Number(s)`, or close to one.
  const bad = ["", " ", " 12", "12 ", "+1", "1e2", "0x10", "0b1", "1_0", "12.0", ".5", "-", "--1", "101", "-1", "\u0661", "１２", "Infinity", "NaN"];
  for (const x of bad) assert.equal(PercentRange.parse(x), undefined, JSON.stringify(x));
  for (const x of [null, undefined, 12, {}, ["1"]]) assert.equal(PercentRange.parse(x as never), undefined);
  assert.equal(SafeIntRange.parse("9007199254740991"), 9007199254740991);
  assert.equal(SafeIntRange.parse("-9007199254740991"), -9007199254740991);
  for (const x of ["9007199254740992", "9007199254740993", "-9007199254740992", "9".repeat(400)]) {
    assert.equal(SafeIntRange.parse(x), undefined, x);
  }
});
