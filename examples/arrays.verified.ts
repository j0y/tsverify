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
