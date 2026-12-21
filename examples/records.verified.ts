// Readonly records: named `type R = { readonly ... }` (or an interface), built
// with literals, copied with `{ ...r, field: value }`, read with `r.field`.
import { arrayOf, Bool, type Int, intRange, invariant, Nat, ensures, optional, record } from "tsverify";

export type Qty = Int<0, 1000>;
export const Qty = intRange(0, 1000);
export type Cents = Int<0, 100_000_000>;
export const Cents = intRange(0, 100_000_000);

export type Item = {
  readonly id: Nat;
  readonly qty: Qty;
  readonly price: Cents; // for the whole line
};

/** Runtime checker for unverified callers: `Item.from(data)` is `Item | undefined`. */
export const Item = record({ id: Nat, qty: Qty, price: Cents });

export interface Cart {
  readonly items: readonly Item[];
  readonly coupon: Int<0, 100> | undefined; // percent off
  readonly locked: boolean;
}

export const Cart = record({ items: arrayOf(Item), coupon: optional(intRange(0, 100)), locked: Bool });

export const EMPTY_CART: Cart = { items: [], coupon: undefined, locked: false };

/** One more of an item; a full line stays full. */
export function addOne(item: Item): Item {
  ensures((r: Item) => r.id === item.id && r.price === item.price);
  if (item.qty === 1000) return item;
  return { ...item, qty: (item.qty + 1) as Qty };
}

/** Both factors are variables: their `Int` ranges bound the product. */
export function lineCost(qty: Qty, unitPrice: Int<0, 1_000_000>): Int<0, 1_000_000_000> {
  return (qty * unitPrice) as Int<0, 1_000_000_000>;
}

/** The cart total, or `undefined` for carts too big to sum safely. */
export function cartTotal(cart: Cart): Int<0, 1_000_000_000> | undefined {
  if (cart.items.length > 10) return undefined;
  let sum = 0;
  for (let i = 0; i < cart.items.length; i++) {
    invariant(0 <= i && i <= cart.items.length);
    invariant(0 <= sum && sum <= 100_000_000 * i);
    sum += cart.items[i].price;
  }
  if (cart.coupon !== undefined) sum = Math.floor((sum * (100 - cart.coupon)) / 100);
  return sum as Int<0, 1_000_000_000>;
}

export function withCoupon(cart: Cart, percent: Int<0, 100>): Cart {
  ensures((r: Cart) => r.items.length === cart.items.length);
  if (cart.locked) return cart;
  return { ...cart, coupon: percent };
}

export function discount(cart: Cart): Int<0, 100> {
  return cart.coupon ?? (0 as Int<0, 100>);
}

export function makeItem(id: Nat, price: Cents): Item {
  const item: Item = { id, qty: 1 as Qty, price };
  return item;
}

// `?.` reads through something that may be `undefined`: if it is, so is the
// whole chain, as in JS. A field that is itself optional isn't wrapped twice.
export type Address = { readonly city: string; readonly zip: string | undefined };
export type Customer = {
  readonly name: string;
  readonly address: Address | undefined;
  readonly tags: readonly string[] | undefined;
};

export function cityOf(c: Customer | undefined): string | undefined {
  return c?.address?.city;
}

export function cityOrUnknown(c: Customer): string {
  return c.address?.city ?? "unknown";
}

export function zipOf(c: Customer): string | undefined {
  return c.address?.zip;
}

export function tagCount(c: Customer): Nat {
  return (c.tags?.length ?? 0) as Nat;
}

export function firstLongTag(c: Customer): string | undefined {
  return c.tags?.find((t) => t.length > 3);
}

// Destructuring: `const { a, b: renamed } = r` reads fields; `const [x, y] = xs`
// reads elements, each proved in range like `xs[i]` (plain TS would give
// `undefined`, typed as the element, on a short array).
export function placeOrName(c: Customer): string {
  const { name, address } = c;
  return address?.city ?? name;
}

/** The longer of the first two tags. */
export function longerOfFirstTwo(c: Customer): string | undefined {
  const tags = c.tags ?? [];
  if (tags.length < 2) return undefined;
  const [first, second] = tags;
  return first.length >= second.length ? first : second;
}

export function otherTags(c: Customer): readonly string[] {
  const tags = c.tags ?? [];
  if (tags.length === 0) return tags;
  const [, ...rest] = tags;
  return rest;
}
