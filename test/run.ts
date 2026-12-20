// Golden tests: every line marked `// expect: <text>` must get a diagnostic
// containing <text>, and no unmarked line may get one.
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { test } from "node:test";
import { verifyFile } from "../src/verify.ts";
import { avg, clamp, get, hottest, lastPercent, splitEvenly, total } from "../examples/ok.ts";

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

for (const file of ["examples/ok.ts", "examples/bad.ts", "examples/subset.ts"]) {
  test(`verify ${file}`, () => {
    const expected = expectations(file);
    const got = verifyFile(file).diagnostics;
    for (const d of got) {
      const want = expected.get(d.line);
      assert.ok(want !== undefined, `unexpected diagnostic at ${file}:${d.line}: ${d.message}`);
      assert.ok(d.message.includes(want), `${file}:${d.line}: got "${d.message}", want "${want}"`);
    }
    for (const [line, want] of expected) {
      assert.ok(got.some((d) => d.line === line), `missing diagnostic at ${file}:${line} ("${want}")`);
    }
  });
}

test("verified code runs as plain TypeScript", () => {
  assert.equal(avg(99, 100), 99);
  assert.equal(get([10, 20, 30], 2), 30);
  assert.equal(clamp(500, -10, 40), 40);
  assert.equal(splitEvenly(-1000, 3), -334);
  assert.equal(hottest([3, -1, 42, 7]), 42);
  assert.equal(total([10_000_000_000, 10_000_000_000]), 20_000_000_000);
  assert.equal(lastPercent([1, 2, 3]), 3);
});
