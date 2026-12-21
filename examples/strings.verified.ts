// Strings: UTF-16 code units, as JS counts them. Indexes are proved in range,
// `+` is proved not to pass the smallest engine's string length limit, and
// only operations whose JS meaning is modelled exactly are allowed.
import { type Int, type Nat, ensures, forall, implies, indexOf, invariant, isCharBoundary, lastIndexOf } from "tsverify";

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

/** The first character, whole: an emoji is two code units, and `s[0]` would be half of it. */
export function initial(s: string): string | undefined {
  if (s.length === 0) return undefined;
  return isCharBoundary(s, 1) ? s.slice(0, 1) : s.slice(0, 2);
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

export type Setting = { readonly key: string; readonly value: string };

/** `"key=value"` split at the first `=`; `indexOf` gives `undefined`, never -1, when there is none. */
export function setting(s: string): Setting | undefined {
  const i = indexOf(s, "=");
  if (i === undefined) return undefined;
  return { key: s.slice(0, i), value: s.slice(i + 1) };
}

/** The part after the last `/`, or all of `s`. */
export function baseName(s: string): string {
  ensures((r: string) => r.length <= s.length);
  const i = lastIndexOf(s, "/");
  return i === undefined ? s : s.slice(i + 1);
}

/** The second field of `a,b,c`: `indexOf` can start after the first comma. */
export function secondField(s: string): string | undefined {
  const i = indexOf(s, ",");
  if (i === undefined) return undefined;
  const j = indexOf(s, ",", i + 1);
  return j === undefined ? s.slice(i + 1) : s.slice(i + 1, j);
}

/** What `indexOf` proves: the match is there, and there is no earlier one. */
export function beforeSpace(s: string): string {
  ensures((r: string) => forall((k: number) => implies(0 <= k && k < r.length, r[k] !== " ")));
  const i = indexOf(s, " ");
  if (i === undefined) return s;
  return s.slice(0, i);
}

/** At most `n` code units, never cutting a character in half. */
export function truncate(s: string, n: Nat): string {
  ensures((r: string) => r.length <= n);
  if (n >= s.length) return s;
  return isCharBoundary(s, n) ? s.slice(0, n) : s.slice(0, n - 1);
}

/** `s[i]` compared, or in a `switch`, may be half a character: nothing new is made from it. */
export function brackets(s: string): Nat {
  let depth = 0;
  for (let i = 0; i < s.length; i++) {
    invariant(0 <= i && i <= s.length);
    invariant(0 <= depth && depth <= i);
    switch (s[i]) {
      case "(":
        depth++;
        break;
      case ")":
        if (depth > 0) depth--;
        break;
    }
  }
  return depth as Nat;
}

// `padStart`/`padEnd` and `join`: the result is proved under the engine's
// length limit, and a fill is proved not to be cut in the middle of a
// character, as `slice` is.
export function isoDate(y: Int<1, 9999>, m: Int<1, 12>, d: Int<1, 31>): string {
  return `${`${y}`.padStart(4, "0")}-${`${m}`.padStart(2, "0")}-${`${d}`.padStart(2, "0")}`;
}

export function tagLine(tags: readonly string[]): string | undefined {
  if (tags.length > 20 || !tags.every((t) => t.length <= 30)) return undefined;
  return tags.join(", ");
}

export function csv(xs: readonly Int<-1000, 1000>[]): string | undefined {
  if (xs.length > 1000) return undefined;
  return xs.join();
}

export function column(s: string): string | undefined {
  if (s.length > 20) return undefined;
  return s.padEnd(20).padStart(22, "|");
}
