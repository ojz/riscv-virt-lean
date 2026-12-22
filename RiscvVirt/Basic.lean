/-!
# Bottom specification: shared vocabulary

The "bottom" is the machine our software runs on: one RISC-V hart, RAM, and
three virtio devices (network, block, entropy). This file holds the few
notions every part of that specification shares.

Nothing in `RiscvVirt` is proved. These are definitions that say what we
*assume* the machine does. They are trusted, so they are kept small and plain.
-/

namespace RiscvVirt

/-- One byte of memory or of device data. -/
abbrev Byte := BitVec 8

/--
The result of asking a specified component to take a step.

* `ok a`: the step happens, with result `a`.
* `disabled`: the step cannot happen in this state. This is not an error; it
  only says the component does not do this now (for example a device cannot
  hand back a buffer it was never given).
* `undefined why`: the software broke the rules the component relies on. From
  here on the specification promises nothing at all. Every theorem about our
  software must therefore show that this outcome is never reached.

`undefined` is how the specification stays honest: wherever we do not know, or
do not want to say, what the real machine does, we say `undefined` instead of
guessing.
-/
inductive Outcome (α : Type) where
  | ok (a : α)
  | disabled
  | undefined (why : String)

namespace Outcome

def bind (x : Outcome α) (f : α → Outcome β) : Outcome β :=
  match x with
  | ok a => f a
  | disabled => disabled
  | undefined why => undefined why

instance : Monad Outcome where
  pure := ok
  bind := bind

/-- The software is obliged to make `c` true; otherwise all bets are off. -/
def require (c : Bool) (why : String) : Outcome Unit :=
  if c then ok () else undefined why

/-- The step is only possible when `c` is true. -/
def enabled (c : Bool) : Outcome Unit :=
  if c then ok () else disabled

end Outcome

/-- Read a little-endian number from bytes (lowest byte first). -/
def leToNat : List Byte → Nat
  | [] => 0
  | b :: bs => b.toNat + 256 * leToNat bs

/-- Write the lowest `len` bytes of `n`, lowest byte first. -/
def natToLe (n : Nat) : (len : Nat) → List Byte
  | 0 => []
  | len + 1 => BitVec.ofNat 8 n :: natToLe (n / 256) len

/-- A range of physical addresses: `len` bytes starting at `addr`. -/
structure Region where
  addr : Nat
  len : Nat

/-- Do two regions share at least one byte? -/
def Region.overlaps (a b : Region) : Bool :=
  decide (0 < a.len ∧ 0 < b.len ∧ a.addr < b.addr + b.len ∧ b.addr < a.addr + a.len)

/-- Is no byte shared between any two regions of the list? -/
def pairwiseDisjoint : List Region → Bool
  | [] => true
  | r :: rs => rs.all (fun s => !r.overlaps s) && pairwiseDisjoint rs

/--
The machine's RAM. `byte a` is the content of physical address `a`; it only
means something for `base ≤ a < base + size`.
-/
structure Ram where
  base : Nat
  size : Nat
  byte : Nat → Byte

namespace Ram

/-- Does the range of `len` bytes at `addr` lie entirely inside RAM? -/
def contains (r : Ram) (addr len : Nat) : Bool :=
  decide (r.base ≤ addr ∧ addr + len ≤ r.base + r.size)

def read (r : Ram) (addr len : Nat) : List Byte :=
  (List.range len).map fun i => r.byte (addr + i)

def write (r : Ram) (addr : Nat) (bytes : List Byte) : Ram :=
  { r with byte := fun a =>
      if addr ≤ a ∧ a < addr + bytes.length then bytes.getD (a - addr) 0 else r.byte a }

def readLe (r : Ram) (addr len : Nat) : Nat :=
  leToNat (r.read addr len)

def writeLe (r : Ram) (addr len value : Nat) : Ram :=
  r.write addr (natToLe value len)

end Ram

end RiscvVirt
