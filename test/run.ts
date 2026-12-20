// Golden tests: every line marked `// expect: <text>` must get a diagnostic
// containing <text>, and no unmarked line may get one.
import assert from "node:assert/strict";
import { readFileSync, rmSync, writeFileSync } from "node:fs";
import { test } from "node:test";
import { ESLint } from "eslint";
import { type Int, type Nat, type SafeInt } from "tsverify";
import tsverifyEslint from "tsverify/eslint";
import { isVerifiedPath, proveFiles } from "../src/check.ts";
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
import { command, firstWord, greet, initial, isCommand, label, noSpaces, parseNat, repeat, spaces } from "../examples/strings.verified.ts";
import { type Action, apply, biggerStep, type Box, faster, isEdit, type Move, nudge, reduce, replayRight, setTo, START, stepRight, weight } from "../examples/unions.verified.ts";
import { addOne, type Cart, cartTotal, discount, EMPTY_CART, type Item, makeItem, type Qty, withCoupon } from "../examples/records.verified.ts";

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
    add(`TSV_StartsWith(${units(s)}, ${units(t)})`, s.startsWith(t));
    add(`TSV_EndsWith(${units(s)}, ${units(t)})`, s.endsWith(t));
    add(`TSV_Concat(${units(s)}, ${units(t)})`, units(s + t));
    const j = rand(s.length + 1);
    const k = j + rand(s.length - j + 1);
    add(`TSV_Slice(${units(s)}, ${j}, ${k})`, units(s.slice(j, k)));
    if (s.length > 0) {
      const at = rand(s.length);
      add(`TSV_At(${units(s)}, ${at})`, units(s[at]!));
      add(`TSV_CodeAt(${units(s)}, ${at})`, s.charCodeAt(at));
    }
  }

  const out = runPrelude(cases.map((c) => `print ${c.dafny}, "\\n";`).join("\n")).trim().split("\n");
  assert.equal(out.length, cases.length);
  cases.forEach((c, i) => assert.equal(out[i], c.js, `${c.dafny}: the model gives ${out[i]}, JS gives ${c.js}`));
});

for (const file of ["examples/ok.verified.ts", "examples/records.verified.ts", "examples/unions.verified.ts", "examples/shop.verified.ts", "examples/strings.verified.ts", "examples/bad.verified.ts", "examples/subset.verified.ts"]) {
  test(`prove ${file}`, () => golden(file, verifyFile(file).diagnostics));
}

test("proving a file proves the verified files it imports", () => {
  const r = proveFiles(["examples/shop.verified.ts"]);
  assert.deepEqual(r.diagnostics, []);
  assert.deepEqual(r.proved, ["examples/shop.verified.ts", "examples/records.verified.ts", "examples/unions.verified.ts"]);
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
  assert.deepEqual(apply(box, { kind: "resize", by: 4 as Int<1, 4> }), { x: 999, y: 0, size: 64 });
  assert.deepEqual(apply(box, { kind: "reset" }), { x: 0, y: 0, size: 1 });
  const m: Move = { kind: "move", dx: 10 as Int<-10, 10>, dy: 0 as Int<-10, 10> };
  assert.equal(faster(m), m);
  assert.deepEqual(faster({ ...m, dx: -3 as Int<-10, 10> }), { kind: "move", dx: -2, dy: 0 });
});

test("verified string code runs as plain TypeScript", () => {
  assert.deepEqual(["0", "42", "999999999999999", "007"].map(parseNat), [0, 42, 999999999999999, 7]);
  assert.deepEqual(["", "4 2", "-1", "1e3", "1000000000000000", "\u0661"].map(parseNat), [undefined, undefined, undefined, undefined, undefined, undefined]);
  assert.equal(label(3 as Int<0, 1000>, false), "3 items, done: false");
  assert.equal(greet("Ann"), "Hello, Ann!");
  assert.equal(greet("x".repeat(101)), undefined);
  assert.deepEqual([firstWord("one two"), firstWord("solo"), firstWord(" lead")], ["one", "solo", ""]);
  assert.deepEqual([initial("\u{1F600}x"), initial("")], ["\ud83d", undefined]); // a code unit, as JS indexes
  assert.deepEqual([isCommand("/go"), isCommand("/go "), isCommand("go")], [true, false, false]);
  assert.deepEqual(["/start", "/quit", "/other", "hi"].map(command), [1, 2, 3, 0]);
  assert.equal(repeat("ab", 3 as Int<0, 100>), "ababab");
  assert.equal(spaces("a b  c"), 3);
  assert.deepEqual([noSpaces("abc"), noSpaces("a c")], [true, false]);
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
