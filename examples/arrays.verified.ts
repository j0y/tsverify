// Building arrays. Immutable style: `[...xs, x]` and `slice`. Or a local
// `T[]` that the function fills with `push` / `xs[i] = v` and then returns.
// A local `T[]` is never aliased: JS arrays are shared by reference, so a
// second name for it would change too.
import { type Int, type Nat, ensures, forall, implies, invariant } from "tsverify";

export type Todo = { readonly id: Nat; readonly title: string; readonly done: boolean };

/** Appending, as a reducer does. */
export function add(todos: readonly Todo[], todo: Todo): readonly Todo[] | undefined {
  ensures((r: readonly Todo[] | undefined) => r === undefined || r.length === todos.length + 1);
  if (todos.length >= 10_000) return undefined;
  return [...todos, todo];
}

/** Removing by index, with two slices. */
export function removeAt(todos: readonly Todo[], i: Nat): readonly Todo[] {
  if (i >= todos.length) return todos;
  return [...todos.slice(0, i), ...todos.slice(i + 1)];
}

/** Filtering into a local array. */
export function open(todos: readonly Todo[]): readonly Todo[] {
  ensures((r: readonly Todo[]) => r.length <= todos.length);
  const out: Todo[] = [];
  for (let i = 0; i < todos.length; i++) {
    invariant(0 <= i && i <= todos.length);
    invariant(out.length <= i);
    if (!todos[i].done) out.push(todos[i]);
  }
  return out;
}

/** Mapping: a new record per element. */
export function completeAll(todos: readonly Todo[]): readonly Todo[] {
  ensures((r: readonly Todo[]) => r.length === todos.length);
  const out: Todo[] = [];
  for (let i = 0; i < todos.length; i++) {
    invariant(0 <= i && i <= todos.length);
    invariant(out.length === i);
    out.push({ ...todos[i], done: true });
  }
  return out;
}

/** Changing elements in place, with the index proved in range. */
export function histogram(values: readonly Int<0, 9>[]): readonly Nat[] {
  ensures((r: readonly Nat[]) => r.length === 10);
  const counts: Nat[] = [0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat, 0 as Nat];
  for (let i = 0; i < values.length; i++) {
    invariant(0 <= i && i <= values.length);
    invariant(counts.length === 10);
    invariant(forall((k: number) => implies(0 <= k && k < 10, counts[k] <= i)));
    const v = values[i];
    counts[v] = (counts[v] + 1) as Nat;
  }
  return counts;
}

/** A helper over a local array: it returns no array, so it can't keep one. */
export function evens(n: Int<0, 1000>): Nat {
  const xs: Nat[] = [];
  for (let i = 0; i < n; i += 2) {
    invariant(0 <= i && i <= n + 1);
    invariant(xs.length <= i);
    xs.push(i as Nat);
  }
  const total = count(xs);
  return total;
}

function count(xs: readonly Nat[]): Nat {
  return xs.length as Nat;
}

// `for…of` walks an array; `xs.entries()` gives the index too. In the body's
// invariants the index is the count of elements done so far.

export function hasTitle(todos: readonly Todo[], title: string): boolean {
  for (const t of todos) {
    if (t.title === title) return true;
  }
  return false;
}

export function doneCount(todos: readonly Todo[]): Nat {
  ensures((r: Nat) => r <= todos.length);
  let n = 0;
  for (const [i, t] of todos.entries()) {
    invariant(0 <= n && n <= i);
    if (t.done) n++;
  }
  return n as Nat;
}

/** A local array can be walked once it is built; `break` leaves the loop. */
export function firstOpenTitles(todos: readonly Todo[], max: Int<0, 100>): readonly string[] {
  ensures((r: readonly string[]) => r.length <= max);
  const out: string[] = [];
  for (const t of todos) {
    invariant(out.length <= max);
    if (out.length === max) break;
    if (!t.done) out.push(t.title);
  }
  const copy: string[] = [];
  for (const [i, title] of out.entries()) {
    invariant(copy.length === i);
    copy.push(title);
  }
  return copy;
}

/** Contracts are exact math: `r[0] + r[1]` may leave the element type's range. */
export function halves(total: Int<0, 100>): readonly Int<0, 50>[] {
  ensures((r: readonly Int<0, 50>[]) => r.length === 2 && r[0] + r[1] === total);
  ensures((r: readonly Int<0, 50>[]) => r.length === 2 && r[0] - total === -r[1] && r[0] * 2 <= total);
  const half = Math.floor(total / 2) as Int<0, 50>;
  return [half, (total - half) as Int<0, 50>];
}

/** The same outside contracts: `-xs[0]` isn't an element of `xs`. */
export function negatedFirst(xs: readonly Int<1, 9>[]): Int<-9, -1> | undefined {
  if (xs.length === 0) return undefined;
  return -xs[0] as Int<-9, -1>;
}
