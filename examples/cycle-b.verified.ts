// The other half of the cycle in cycle-a.verified.ts (test fixture).
import { type Nat } from "tsverify";
import { a } from "./cycle-a.verified.ts";

export function b(n: Nat): Nat {
  if (n === 0) return n;
  const r = a(0 as Nat);
  return r;
}
