// Strings: UTF-16 code units, as JS counts them. Indexes are proved in range,
// `+` is proved not to pass the smallest engine's string length limit, and
// only operations whose JS meaning is modelled exactly are allowed.
import { type Int, type Nat, ensures, forall, implies, invariant } from "tsverify";

export type Digit = Int<0, 9>;

/** Parses decimal digits; no answer for anything else, or for more than 15 digits' worth. */
export function parseNat(s: string): Nat | undefined {
  if (s.length === 0) return undefined;
  let n = 0;
  for (let i = 0; i < s.length; i++) {
    invariant(0 <= i && i <= s.length);
    invariant(0 <= n && n <= 999_999_999_999_999);
    const c = s.charCodeAt(i);
    if (c < 48 || c > 57) return undefined;
    if (n > 99_999_999_999_999) return undefined;
    n = n * 10 + (c - 48);
  }
  return n as Nat;
}

/** Templates print integers and booleans as JS does. */
export function label(count: Int<0, 1000>, done: boolean): string {
  return `${count} items, done: ${done}`;
}

export function greet(name: string): string | undefined {
  if (name.length > 100) return undefined;
  return "Hello, " + name + "!";
}

/** The first word: everything before the first space. */
export function firstWord(s: string): string {
  ensures((r: string) => r.length <= s.length);
  for (let i = 0; i < s.length; i++) {
    invariant(0 <= i && i <= s.length);
    if (s[i] === " ") return s.slice(0, i);
  }
  return s;
}

export function initial(s: string): string | undefined {
  if (s.length === 0) return undefined;
  return s[0];
}

export function isCommand(s: string): boolean {
  return s.startsWith("/") && !s.endsWith(" ") && !s.includes("  ");
}

/** A string `switch`: cases compare by value. */
export function command(s: string): Int<0, 3> {
  switch (s) {
    case "/start":
      return 1 as Int<0, 3>;
    case "/stop":
    case "/quit":
      return 2 as Int<0, 3>;
    default:
      return isCommand(s) ? (3 as Int<0, 3>) : (0 as Int<0, 3>);
  }
}

/** Repeats `s` `times` times, staying far below every engine's string limit. */
export function repeat(s: string, times: Int<0, 100>): string | undefined {
  if (s.length > 1000) return undefined;
  let out = "";
  for (let i = 0; i < times; i++) {
    invariant(0 <= i && i <= times);
    invariant(out.length === s.length * i);
    out += s;
  }
  return out;
}

/** Counts spaces; contracts can quantify over code units. */
export function spaces(s: string): Nat {
  ensures((r: Nat) => r <= s.length);
  let n = 0;
  for (let i = 0; i < s.length; i++) {
    invariant(0 <= i && i <= s.length);
    invariant(0 <= n && n <= i);
    if (s.charCodeAt(i) === 32) n++;
  }
  return n as Nat;
}

export function noSpaces(s: string): boolean {
  ensures((r: boolean) => implies(r, forall((k: number) => implies(0 <= k && k < s.length, s.charCodeAt(k) !== 32))));
  for (let i = 0; i < s.length; i++) {
    invariant(0 <= i && i <= s.length);
    invariant(forall((k: number) => implies(0 <= k && k < i, s.charCodeAt(k) !== 32)));
    if (s.charCodeAt(i) === 32) return false;
  }
  return true;
}
