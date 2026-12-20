// Calls between verified files: types, records, unions, constants and
// functions imported from other *.verified.ts files. Their contracts are what
// this file's proof relies on; tsverify proves those files in the same run.
import { type Int, type Nat, ensures, implies } from "tsverify";
import { addOne, type Cart, cartTotal, EMPTY_CART, type Item, type Qty } from "./records.verified.ts";
import { type Action, type Counter, isEdit, reduce, START } from "./unions.verified.ts";

/** A one-line cart, built from another file's record types. */
export function single(id: Nat, price: Int<0, 100_000_000>): Cart {
  const item: Item = { id, qty: 1 as Qty, price };
  return { ...EMPTY_CART, items: [item] };
}

/** `addOne` promises to keep `id` and `price`: this proof relies on that. */
export function bumped(item: Item): Nat {
  ensures((r: Nat) => r === item.id);
  const more = addOne(item);
  return more.id;
}

/** A function with a loop (a Dafny method) from another file. */
export function totalOrZero(cart: Cart): Int<0, 1_000_000_000> {
  const t = cartTotal(cart);
  return t ?? (0 as Int<0, 1_000_000_000>);
}

/** Another file's reducer and union, and its function in a contract. */
export function applyIfEdit(state: Counter, action: Action): Counter {
  ensures((r: Counter) => implies(!isEdit(action), r.count === state.count && r.step === state.step));
  if (!isEdit(action)) return state;
  const next = reduce(state, action);
  return next;
}

export function restart(): Counter {
  return reduce(START, { kind: "inc" });
}
