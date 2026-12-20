// Plain `tsc` rejects these: an Int can only come from a checked source.
// (Excluded from the project's tsconfig; the tests type-check it on its own.)
import { Nat, record } from "tsverify";
import { type Percent, Percent as PercentRange, avg } from "../ok.verified.ts";
import { addOne, Qty } from "../records.verified.ts";

export const fromIgnored = avg(PercentRange.from(42), 50 as Percent); // expect: | undefined' is not assignable to parameter of type 'Percent'
export const plain = avg(42, 50 as Percent); // expect: 'number' is not assignable
export const float: Percent = 1.823472; // expect: 'number' is not assignable

// A checker that doesn't match the type: `Item` also needs `price`.
const ItemWithoutPrice = record({ id: Nat, qty: Qty });
export function bump(data: unknown) {
  const item = ItemWithoutPrice.from(data);
  return item && addOne(item); // expect: Property 'price' is missing
}
