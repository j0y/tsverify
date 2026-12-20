// Golden tests: every line marked `// expect: <text>` must get a diagnostic
// containing <text>, and no unmarked line may get one.
import assert from "node:assert/strict";
import { readFileSync, rmSync, writeFileSync } from "node:fs";
import { test } from "node:test";
import { checkFiles, isVerifiedSource } from "../src/check.ts";
import { lintFiles } from "../src/lint.ts";
import { type Diagnostic, verifyFile } from "../src/verify.ts";
import { scores, second, warmest } from "../examples/caller.ts";
import {
  avg,
  type Cents,
  type Celsius,
  clamp,
  get,
  hottest,
  lastPercent,
  type Percent,
  Percent as PercentRange,
  splitEvenly,
  total,
} from "../examples/ok.ts";
import { type Int, type Nat, type SafeInt } from "tsverify";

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

function golden(file: string, got: Diagnostic[]): void {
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

for (const file of ["examples/ok.ts", "examples/bad.ts", "examples/subset.ts"]) {
  test(`verify ${file}`, () => golden(file, verifyFile(file).diagnostics));
}

for (const file of ["examples/caller.ts", "examples/caller-bad.ts"]) {
  test(`lint ${file}`, () => golden(file, lintFiles([file])));
}

test("tsc rejects unchecked Ints", () => {
  const file = "examples/tsc-errors/unchecked.ts";
  const got = verifyFile(file).diagnostics;
  assert.ok(got.every((d) => d.source === "typescript"));
  golden(file, got);
});

test("verified code runs as plain TypeScript", () => {
  assert.equal(avg(99 as Percent, 100 as Percent), 99);
  assert.equal(get([10, 20, 30] as Percent[], 2 as Nat), 30);
  assert.equal(clamp(500 as SafeInt, -10 as Celsius, 40 as Celsius), 40);
  assert.equal(splitEvenly(-1000 as Cents, 3 as Int<1, 1000>), -334);
  assert.equal(hottest([3, -1, 42, 7] as Celsius[]), 42);
  assert.equal(total([10_000_000_000, 10_000_000_000] as Cents[]), 20_000_000_000);
  assert.equal(lastPercent([1, 2, 3] as Percent[]), 3);
  assert.deepEqual([scores, second, warmest], [[10, 20, 30], 20, 60]);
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

test("the tests' own casts pass lint", () => {
  assert.deepEqual(lintFiles(["test/run.ts"]), []);
});

test("the @tsverify marker is read from the leading comments only", () => {
  assert.equal(isVerifiedSource("// @tsverify\nexport const x = 1;"), true);
  assert.equal(isVerifiedSource("#!/usr/bin/env node\n// some header\n/* @tsverify */\nlet x;"), true);
  assert.equal(isVerifiedSource("export const x = 1;\n// @tsverify"), false);
  assert.equal(isVerifiedSource("// @tsverifying\nlet x;"), false);
  assert.equal(isVerifiedSource('const s = "// @tsverify";'), false);
});

test("marked files are proved, all others linted and type-checked", () => {
  const r = checkFiles(["examples/ok.ts", "examples/caller.ts", "test/run.ts"]);
  assert.deepEqual(r.diagnostics, []);
  assert.deepEqual(r.verified, ["examples/ok.ts"]);
  assert.deepEqual(r.linted, ["examples/caller.ts", "test/run.ts"]);

  const bad = checkFiles(["examples/bad.ts", "examples/caller-bad.ts", "examples/tsc-errors/unchecked.ts"]);
  const sources = new Set(bad.diagnostics.map((d) => `${d.file} ${d.source}`));
  assert.deepEqual([...sources].sort(), [
    "examples/bad.ts proof",
    "examples/caller-bad.ts lint",
    "examples/tsc-errors/unchecked.ts typescript",
  ]);
});

test("an unmarked file that fits the subset gets a hint to mark it", () => {
  const ok = checkFiles(["examples/caller.ts"]); // not in the subset: no hint
  assert.deepEqual(ok.diagnostics, []);
  const copy = "examples/tsc-errors/unmarked.ts"; // tsc-errors/ is outside the project
  writeFileSync(copy, readFileSync("examples/ok.ts", "utf8").replace("// @tsverify\n", "").replaceAll('"./', '"../'));
  try {
    const r = checkFiles([copy]);
    assert.equal(r.verified.length, 0);
    assert.match(r.diagnostics[0]!.message, /add `\/\/ @tsverify` at the top/);
  } finally {
    rmSync(copy);
  }
});
