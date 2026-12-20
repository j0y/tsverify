// Golden tests: every line marked `// expect: <text>` must get a diagnostic
// containing <text>, and no unmarked line may get one.
import assert from "node:assert/strict";
import { readFileSync, rmSync, writeFileSync } from "node:fs";
import { test } from "node:test";
import { ESLint } from "eslint";
import { type Int, type Nat, type SafeInt } from "tsverify";
import tsverifyEslint from "tsverify/eslint";
import { isVerifiedPath, proveFiles } from "../src/check.ts";
import { verifyFile } from "../src/verify.ts";
import { first, half, scoreAt, warmest } from "../examples/caller.ts";
import {
  avg,
  type Cents,
  type Celsius,
  clamp,
  get,
  hottest,
  lastOr,
  type Percent,
  Percent as PercentRange,
  splitEvenly,
  total,
} from "../examples/ok.verified.ts";
import { type Action, biggerStep, isEdit, reduce, setTo, START, weight } from "../examples/unions.verified.ts";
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

for (const file of ["examples/ok.verified.ts", "examples/records.verified.ts", "examples/unions.verified.ts", "examples/shop.verified.ts", "examples/bad.verified.ts", "examples/subset.verified.ts"]) {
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

test("from and is never throw", () => {
  for (const bad of [1.823472, -1, 101, NaN, Infinity, "50", null, undefined, {}]) {
    assert.equal(PercentRange.from(bad), undefined);
    assert.equal(PercentRange.is(bad), false);
  }
  assert.equal(PercentRange.from(0), 0);
  assert.equal(PercentRange.from(100), 100);
  assert.equal(PercentRange.is(-0), true);
});
