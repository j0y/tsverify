// Constructs outside the verified subset are rejected before any proof runs.
import { type Int, type SafeInt, requires } from "tsverify";

export function parse(s: string): SafeInt { // expect: type `string` is not in the verified subset
  return JSON.parse(s);
}

export function float(x: number): SafeInt { // expect: plain `number` is not allowed
  return x as SafeInt;
}

export function truthy(x: SafeInt): SafeInt {
  if (x) return 1 as SafeInt; // expect: condition must be a boolean
  return 0 as SafeInt;
}

export function push(xs: SafeInt[]): SafeInt { // expect: mutable arrays are not in the subset
  return xs.length as SafeInt;
}

export function random(): SafeInt {
  return Math.round(Math.random()) as SafeInt; // expect: `Math.round` is not in the verified subset
}

export function looseEq(a: SafeInt, b: SafeInt): boolean {
  return a == b; // expect: use `===`
}

export function needsPositive(x: SafeInt): SafeInt {
  requires(x > 0); // expect: exported functions are called from unverified code
  return x;
}

export function either(x: Int<0, 1> | Int<5, 6>): SafeInt { // expect: unions are only supported as `T | undefined`
  return x as SafeInt;
}

export function nullable(x: SafeInt | null): SafeInt { // expect: unions are only supported as `T | undefined`
  return x ?? (0 as SafeInt);
}

export function bumpMaybe(x: SafeInt | undefined): SafeInt | undefined {
  let y = x;
  if (y !== undefined) y++; // expect: `++`/`--` on a `T | undefined` variable
  return y;
}
