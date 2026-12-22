import RiscvVirt.Basic

/-!
# Bottom specification: format descriptions and what it means to parse one

This file is the meaning of a format description: what a parser generated
from it must do. It is TRUSTED: the description of the
moment the image starts (`RiscvVirt/PowerOn.lean`) says what the device
tree in memory tells about the machine by way of a format description
(`RiscvVirt/Fdt.lean`), and this file says what such a description means.
It is meant to be read against the standards the descriptions transcribe, so
it is kept small and plain. It imports nothing but the shared vocabulary of
the bottom.

It also holds two small notions the meaning needs and the layers above share:
the width of a number in bytes (`Width`), and bytes read as a number with the
most significant byte first (`beToNat`).

## Positions, windows and slots

Parsing walks forward through a list of bytes `bs`. Its state (`PS`) is a
position, counted in bytes from the start of the whole input, and a row of
numbered slots, each holding a number. All slots start at zero. A description
writes values into slots (a number read, or where a piece of the input lies
and how long it is), and later parts of the description may use them, for
instance as a length.

Parsing happens inside a window: it may not read at or beyond the window's
end `lim`. At the top the window is the whole input; `window` narrows it.

## Lengths

A length (`Len`) is a small expression over slots: a constant, the value of
a slot, a sum, a product with a constant, and a rounding up to a multiple of
a constant (`alignTo`). It is evaluated exactly, in natural numbers, with no
limit on size (`Len.eval`). A length too large for the window makes the
parse fail. A length of 2^64 or more makes a condition, `set` and `at` fail
outright. In the other pieces such a length fails only by being too large
for the window, which it is for every input shorter than 2^64 bytes; the
one trusted use reads a device tree, whose length is a 32-bit number.

## The pieces of a description

* `num w big r`: a number of `w` bytes (1, 2, 4 or 8), most significant byte
  first if `big`. Its role (`Role2`): `skip` ignores it; `expect v` demands
  it equal `v`; `keep i` puts it into slot `i`; `keepIf lo hi i` demands
  `lo ≤ v ≤ hi` and puts it into slot `i`.
* `bytes n t`: the next `n` bytes, whatever they hold. If `t` is
  `slice io il`, slot `io` receives their position and slot `il` their
  number (the bytes themselves are not copied: the caller reads them
  later).
* `window n whole f`: the next `n` bytes must exist, and `f` must parse
  inside exactly those bytes. If `whole`, `f` must use all of them;
  otherwise what `f` leaves is skipped. Either way the window's bytes are
  then behind the position.
* `padTo k`: skip to the next position that is a multiple of `k`, counted
  from the start of the input.
* `cstr max t`: bytes up to and including the first zero byte, at most `max`
  bytes in all (the zero included), inside the window. `slice io il` gives
  the position and the length of the text before the zero.
* `rep n f`: `f`, `n` times over. Each element is parsed after the one
  before. Slots written by `f` hold the values of the LAST element. Since
  every element takes at least one byte (a description is well formed only
  then), a count larger than the bytes left in the window fails at once.
* `repToEnd f`: `f` again and again until the window is used up exactly.
  Slots hold the last element's values.
* `find f i key`: `f` again and again, as `repToEnd`, but stopping after the
  first element whose slot `i` equals `key` (evaluated once, before the first
  element). The slots then hold what that element wrote (and anything
  earlier elements wrote and it did not). The position is right after it;
  the rest of the window is not looked at. If the window ends before such an
  element, or an element fails, the parse fails.
* `seq a b`: `a`, then `b` from where `a` stopped.

Pieces added for formats with nesting and lookups:

* `ite c a b`: if the condition `c` holds, `a`, otherwise `b`. A condition
  (`Cnd`) compares two lengths: `eq x y` (equal) or `le x y` (`x` at most
  `y`). If either length is 2^64 or more, the parse fails.
* `set i e`: slot `i` becomes the length `e`; fails if `e` is 2^64 or more.
  Takes no bytes.
* `sub i e`: slot `i` becomes its value minus `e`; fails if `e` is larger
  than the slot. Takes no bytes.
* `test i t`: slot `i` becomes 1 if the next bytes, inside the window, are
  exactly the bytes `t`, and 0 otherwise (also when fewer bytes are left).
  Takes no bytes.
* `at p e cap f`: a look elsewhere in the input. It needs `p ≤ e`, `e` at
  most the length of the whole input, and `e` below 2^64; otherwise it
  fails. Then `f` is parsed from position `p` in the window that ends at
  `e` or at `p + cap`, whichever comes first (so `f` sees at most `cap`
  bytes). If `f` fails, so does `at`. If it succeeds, the slots are what
  `f` left and the position is where it was before `at`: `at` takes no
  bytes of the current window. Positions are always counted from the start
  of the whole input, so `p` and `e` may lie outside the current window:
  `at` IGNORES the enclosing window altogether, and is bounded only by the
  length of the whole input.

`Fmt2.nop` (zero bytes, always succeeds) and `Fmt2.fail` (never succeeds)
are names for two pieces above, `bytes 0` and `cstr 0`: a text of at most
zero bytes cannot hold its closing zero byte, so `cstr 0` always fails.

The specification is `Fmt2.run bs f lim s`: from state `s`, in the window
ending at `lim`, either `none` (the bytes do not have the format) or the
state after. It is total. Repetitions recurse on a count of rounds (`fuel`)
that starts at the number of bytes left in the window; since every element
takes at least one byte in a well-formed description, that many rounds
always suffice (more fuel changes nothing; that fact is not needed to read
this file: with too little fuel a
repetition fails, it never invents a result).
`Fmt2.parse f bs` runs `f` on the whole input from position 0 with every
slot zero; a format describes a prefix of the input, and the final position
says how many bytes it took.

Nothing about code is said here. A parser generated from a description, and
the proof that it does what this file says, belong elsewhere and are not
trusted.
-/

namespace RiscvVirt

/-- The width of a number in memory or in a format: 1, 2, 4 or 8 bytes. -/
inductive Width where
  | b1 | b2 | b4 | b8
  deriving DecidableEq, Repr

/-- The number of bytes of a width. -/
def Width.bytes : Width → Nat
  | .b1 => 1
  | .b2 => 2
  | .b4 => 4
  | .b8 => 8

/-- Bytes read as a number, most significant first. -/
def beToNat (bs : List Byte) : Nat := leToNat bs.reverse

/-- The number the bytes `bs` hold, most significant byte first if `big`, least significant first otherwise. -/
def numVal (big : Bool) (bs : List Byte) : Nat := if big then beToNat bs else leToNat bs

end RiscvVirt

namespace RiscvVirt.Parse

open RiscvVirt

/-- `n` rounded up to a multiple of `k`; `n` itself for `k = 0`. -/
def alignTo (k n : Nat) : Nat := if k = 0 then n else (n + (k - 1)) / k * k

/-- A length: a small expression over the slots. -/
inductive Len where
  /-- the number `n` -/
  | const (n : Nat)
  /-- the value of slot `i` -/
  | slot (i : Nat)
  /-- the sum -/
  | add (a b : Len)
  /-- `k` times `a` -/
  | mulConst (k : Nat) (a : Len)
  /-- `a` rounded up to a multiple of `k` -/
  | alignUp (k : Nat) (a : Len)
  deriving DecidableEq, Repr

/-- The value of a length, exactly, given the slots. -/
def Len.eval (sl : Nat → Nat) : Len → Nat
  | .const n => n
  | .slot i => sl i
  | .add a b => a.eval sl + b.eval sl
  | .mulConst k a => k * a.eval sl
  | .alignUp k a => alignTo k (a.eval sl)

/-- What happens to a number read from the input. -/
inductive Role2 where
  /-- ignored -/
  | skip
  /-- must equal `v` -/
  | expect (v : Nat)
  /-- put into slot `i` -/
  | keep (i : Nat)
  /-- must lie between `lo` and `hi`, both included, and is put into slot `i` -/
  | keepIf (lo hi i : Nat)
  deriving DecidableEq, Repr

/-- What happens to a run of bytes: nothing, or its position and length go into two slots. -/
inductive Take where
  | skip
  | slice (io il : Nat)
  deriving DecidableEq, Repr

/-- A condition on the slots: two lengths equal, or the first at most the second. -/
inductive Cnd where
  | eq (a b : Len)
  | le (a b : Len)
  deriving DecidableEq, Repr

/-- The two lengths a condition compares. -/
def Cnd.lhs : Cnd → Len
  | .eq a _ => a
  | .le a _ => a

def Cnd.rhs : Cnd → Len
  | .eq _ b => b
  | .le _ b => b

/--
The value of a condition: `none` if either length is 2^64 or more (the parse
then fails), otherwise whether it holds.
-/
def Cnd.eval (sl : Nat → Nat) (c : Cnd) : Option Bool :=
  if c.lhs.eval sl < 2 ^ 64 ∧ c.rhs.eval sl < 2 ^ 64 then
    some (match c with
      | .eq a b => decide (a.eval sl = b.eval sl)
      | .le a b => decide (a.eval sl ≤ b.eval sl))
  else none

/-- A format whose layout may depend on the data. -/
inductive Fmt2 where
  | num (w : Width) (big : Bool) (r : Role2)
  | bytes (n : Len) (t : Take)
  | window (n : Len) (whole : Bool) (f : Fmt2)
  | padTo (k : Nat)
  | cstr (max : Nat) (t : Take)
  | rep (n : Len) (f : Fmt2)
  | repToEnd (f : Fmt2)
  | find (f : Fmt2) (i : Nat) (key : Len)
  | seq (a b : Fmt2)
  | ite (c : Cnd) (a b : Fmt2)
  | set (i : Nat) (e : Len)
  | sub (i : Nat) (e : Len)
  | test (i : Nat) (t : List Byte)
  | at (p e : Len) (cap : Nat) (f : Fmt2)
  deriving DecidableEq, Repr

/-- The state of a parse: the position from the start of the input, and the slots. -/
structure PS where
  pos : Nat
  sl : Nat → Nat

/-- Slot `i` set to `v`. -/
def PS.set (s : PS) (i v : Nat) : PS := { s with sl := fun j => if j = i then v else s.sl j }

/-- The state moved to position `p`. -/
def PS.at (s : PS) (p : Nat) : PS := { s with pos := p }

/-- What a role makes of the number `v`, the position being already past it. -/
def Role2.apply : Role2 → Nat → PS → Option PS
  | .skip, _, s => some s
  | .expect c, v, s => if v = c then some s else none
  | .keep i, v, s => some (s.set i v)
  | .keepIf lo hi i, v, s => if lo ≤ v ∧ v ≤ hi then some (s.set i v) else none

/-- What a run of `n` bytes at position `p` leaves in the slots. -/
def Take.apply : Take → Nat → Nat → PS → PS
  | .skip, _, _, s => s
  | .slice io il, p, n, s => (s.set io p).set il n

/-- The first `j < m` such that the byte at `p + j` exists and is zero. -/
def zeroAt (bs : List Byte) (p : Nat) : Nat → Option Nat
  | 0 => none
  | m + 1 => if bs[p]? = some 0 then some 0 else (zeroAt bs (p + 1) m).map (· + 1)

/-- `g` exactly `n` times. -/
def repN (g : PS → Option PS) : Nat → PS → Option PS
  | 0, s => some s
  | n + 1, s => (g s).bind (repN g n)

/-- `g` until the position reaches `lim`, at most `fuel` times (then failure). -/
def repEnd (g : PS → Option PS) (lim : Nat) : Nat → PS → Option PS
  | 0, s => if lim ≤ s.pos then some s else none
  | fuel + 1, s => if lim ≤ s.pos then some s else (g s).bind (repEnd g lim fuel)

/-- `g` until slot `i` of a result equals `K`, failing at `lim` or after `fuel` times. -/
def findEnd (g : PS → Option PS) (i K lim : Nat) : Nat → PS → Option PS
  | 0, _ => none
  | fuel + 1, s =>
    if lim ≤ s.pos then none else
    match g s with
    | none => none
    | some s' => if s'.sl i = K then some s' else findEnd g i K lim fuel s'

/--
The specification: from the state `s`, in the window that ends at position
`lim`, the state after the format, or `none`.
-/
def Fmt2.run (bs : List Byte) : Fmt2 → Nat → PS → Option PS
  | .num w big r, lim, s =>
    if s.pos + w.bytes ≤ lim then
      r.apply (numVal big ((bs.drop s.pos).take w.bytes)) (s.at (s.pos + w.bytes))
    else none
  | .bytes n t, lim, s =>
    if s.pos + n.eval s.sl ≤ lim then some (t.apply s.pos (n.eval s.sl) (s.at (s.pos + n.eval s.sl)))
    else none
  | .window n whole f, lim, s =>
    if s.pos + n.eval s.sl ≤ lim then
      match f.run bs (s.pos + n.eval s.sl) s with
      | some s' =>
        if whole = true ∧ s'.pos ≠ s.pos + n.eval s.sl then none else some (s'.at (s.pos + n.eval s.sl))
      | none => none
    else none
  | .padTo k, lim, s => if alignTo k s.pos ≤ lim then some (s.at (alignTo k s.pos)) else none
  | .cstr max t, lim, s =>
    match zeroAt bs s.pos (min max (lim - s.pos)) with
    | some j => some (t.apply s.pos j (s.at (s.pos + j + 1)))
    | none => none
  | .rep n f, lim, s =>
    if n.eval s.sl ≤ lim - s.pos then repN (fun s => f.run bs lim s) (n.eval s.sl) s else none
  | .repToEnd f, lim, s => repEnd (fun s => f.run bs lim s) lim (lim - s.pos) s
  | .find f i key, lim, s => findEnd (fun s => f.run bs lim s) i (key.eval s.sl) lim (lim - s.pos) s
  | .seq a b, lim, s => (a.run bs lim s).bind (fun s' => b.run bs lim s')
  | .ite c a b, lim, s =>
    match c.eval s.sl with
    | some true => a.run bs lim s
    | some false => b.run bs lim s
    | none => none
  | .set i e, _, s => if e.eval s.sl < 2 ^ 64 then some (s.set i (e.eval s.sl)) else none
  | .sub i e, _, s => if e.eval s.sl ≤ s.sl i then some (s.set i (s.sl i - e.eval s.sl)) else none
  | .test i t, lim, s =>
    some (s.set i (if s.pos + t.length ≤ lim ∧ (bs.drop s.pos).take t.length = t then 1 else 0))
  | .at p e cap f, _, s =>
    if p.eval s.sl ≤ e.eval s.sl ∧ e.eval s.sl ≤ bs.length ∧ e.eval s.sl < 2 ^ 64 then
      (f.run bs (min (e.eval s.sl) (p.eval s.sl + cap)) (s.at (p.eval s.sl))).map (·.at s.pos)
    else none

/-- Nothing: takes no bytes and always succeeds. -/
def Fmt2.nop : Fmt2 := .bytes (.const 0) .skip

/-- Failure: a zero byte looked for among no bytes is never found. -/
def Fmt2.fail : Fmt2 := .cstr 0 .skip

/-- The format on the whole input, from position 0 with all slots zero. -/
def Fmt2.parse (f : Fmt2) (bs : List Byte) : Option PS := f.run bs bs.length ⟨0, fun _ => 0⟩

end RiscvVirt.Parse
