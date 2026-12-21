// Tagged unions: inline variants told apart by a string tag. A `switch` on
// the tag, or `a.kind === "..."`, narrows to one variant; its fields can only
// be read after that. This is the shape of a React `useReducer` reducer.
import { Bool, type Int, intRange, literal, Nat, ensures, record, union } from "tsverify";

export type Count = Int<0, 99>;

export type Counter = { readonly count: Count; readonly step: Int<1, 10>; readonly frozen: boolean };

export type Action =
  | { readonly kind: "inc" }
  | { readonly kind: "dec" }
  | { readonly kind: "setStep"; readonly step: Int<1, 10> }
  | { readonly kind: "set"; readonly to: Nat }
  | { readonly kind: "freeze" };

export const Action = union(
  record({ kind: literal("inc") }),
  record({ kind: literal("dec") }),
  record({ kind: literal("setStep"), step: intRange(1, 10) }),
  record({ kind: literal("set"), to: Nat }),
  record({ kind: literal("freeze") }),
);
export const Counter = record({ count: intRange(0, 99), step: intRange(1, 10), frozen: Bool });

export const START: Counter = { count: 0 as Count, step: 1 as Int<1, 10>, frozen: false };

/** Total over every action: a frozen counter ignores them all, counts saturate at 0 and 99. */
export function reduce(state: Counter, action: Action): Counter {
  ensures((r: Counter) => r.step >= 1);
  if (state.frozen) return state;
  switch (action.kind) {
    case "inc":
      return { ...state, count: Math.min(state.count + state.step, 99) as Count };
    case "dec":
      return { ...state, count: Math.max(state.count - state.step, 0) as Count };
    case "setStep":
      return { ...state, step: action.step };
    case "set": {
      if (action.to > 99) return state; // out of range: no change
      return { ...state, count: action.to as Count };
    }
    case "freeze":
      return { ...state, frozen: true };
  }
}

/** The tag can be compared directly, too. */
export function isEdit(action: Action): boolean {
  return action.kind === "set" || action.kind === "setStep";
}

/** Grouped cases share a body; `default` takes the rest. */
export function weight(action: Action): Int<0, 2> {
  switch (action.kind) {
    case "inc":
    case "dec":
      return 1 as Int<0, 2>;
    case "set":
      return 2 as Int<0, 2>;
    default:
      return 0 as Int<0, 2>;
  }
}

/** Building actions: the tag picks the variant. */
export function setTo(n: Nat): Action {
  if (n === 0) return { kind: "dec" };
  return { kind: "set", to: n };
}

/** A copy of a narrowed variant keeps its variant. */
export function biggerStep(action: Action): Action {
  if (action.kind !== "setStep") return action;
  if (action.step === 10) return action;
  return { ...action, step: (action.step + 1) as Int<1, 10> };
}

// Variants can also be named records (or interfaces). A `Move` is an `Event`,
// and narrowing an `Event` gives a `Move`, as in TS.
export type Move = { readonly kind: "move"; readonly dx: Int<-10, 10>; readonly dy: Int<-10, 10> };
export interface Resize {
  readonly kind: "resize";
  readonly by: Int<1, 4>;
}
export type Reset = { readonly kind: "reset" };
export type Event = Move | Resize | Reset;
export const Move = record({ kind: literal("move"), dx: intRange(-10, 10), dy: intRange(-10, 10) });
export const Resize = record({ kind: literal("resize"), by: intRange(1, 4) });
export const Reset = record({ kind: literal("reset") });
export const Event = union(Move, Resize, Reset);

export type Box = { readonly x: Int<-1000, 1000>; readonly y: Int<-1000, 1000>; readonly size: Int<1, 64> };

/** Takes one variant only. */
export function nudge(box: Box, m: Move): Box {
  const x = Math.min(Math.max(box.x + m.dx, -1000), 1000) as Int<-1000, 1000>;
  const y = Math.min(Math.max(box.y + m.dy, -1000), 1000) as Int<-1000, 1000>;
  return { ...box, x, y };
}

/** Builds one variant; it is an `Event` wherever one is expected. */
export function stepRight(): Move {
  return { kind: "move", dx: 1 as Int<-10, 10>, dy: 0 as Int<-10, 10> };
}

export function apply(box: Box, e: Event): Box {
  switch (e.kind) {
    case "move":
      return nudge(box, e); // `e` is narrowed to `Move`
    case "resize": {
      const size = Math.min(box.size * e.by, 64) as Int<1, 64>;
      return { ...box, size };
    }
    case "reset":
      return { x: 0 as Int<-1000, 1000>, y: 0 as Int<-1000, 1000>, size: 1 as Int<1, 64> };
  }
}

/** A variant value goes where the union is expected. */
export function replayRight(box: Box): Box {
  const e = stepRight();
  return apply(box, e);
}

/** A narrowed copy keeps its variant type. */
export function faster(m: Move): Move {
  if (m.dx === 10) return m;
  return { ...m, dx: (m.dx + 1) as Int<-10, 10> };
}

// String-literal unions: the value is one of the strings, and stays a string.
export type Unit = "km" | "mi";
export const Unit = union(literal("km"), literal("mi"));

/** Exhaustive `switch`: no `default`, since `tsc` and the proof both know the cases. */
export function metres(unit: Unit): Int<1000, 1609> {
  switch (unit) {
    case "km":
      return 1000 as Int<1000, 1609>;
    case "mi":
      return 1609 as Int<1000, 1609>;
  }
}

/** Written inline, too; templates print the string. */
export function rateLabel(kind: "fixed" | "metered", unit: Unit): string {
  return kind === "fixed" ? "flat" : `per ${unit}`;
}

/** A string becomes a `Unit` by a cast the verifier proves. */
export function unitOf(s: string): Unit | undefined {
  if (s === "km" || s === "mi") return s as Unit;
  return undefined;
}

export function otherUnit(u: Unit): Unit {
  ensures((r: Unit) => r !== u);
  return u === "km" ? "mi" : "km";
}

export type Tariff = { readonly kind: "fixed" | "metered"; readonly unit: Unit; readonly rate: Int<0, 100_000> };

export function toggled(t: Tariff): Tariff {
  return { ...t, kind: t.kind === "fixed" ? "metered" : "fixed" };
}

// Number-literal unions: `1 | 2 | 3` is the range Int<1, 3>; with gaps, only the listed values.
export type Slot = 1 | 2 | 3 | 4 | 5;
export type Turn = 0 | 90 | 180 | 270;

export function nextSlot(s: Slot): Slot {
  return s === 5 ? 1 : ((s + 1) as Slot);
}

export function rotate(t: Turn): Turn {
  ensures((r: Turn) => r !== t);
  return t === 270 ? 0 : ((t + 90) as Turn);
}

export function turnOf(n: Nat): Turn | undefined {
  if (n === 0 || n === 90 || n === 180 || n === 270) return n as Turn;
  return undefined;
}
