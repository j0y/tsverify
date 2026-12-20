// Verified files may not import each other in a cycle (test fixture).
import { type Nat } from "tsverify";
import { b } from "./cycle-b.verified.ts";

export function a(n: Nat): Nat {
  const r = b(n);
  return r;
}
