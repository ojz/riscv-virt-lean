-- The hand-written part of the RISC-V model, as this package uses it.
--
-- The Sail specification leaves a number of functions to be supplied from
-- outside. Upstream supplies them as axioms. This package declares no axiom
-- and does not guess either. So each one is given in one of three ways:
--
--   * exactly, where the answer is certain;
--   * as an error, where the function has an effect. The machine model turns
--     every such error into "undefined";
--   * as an `opaque` constant, where the function is pure. Nothing can be
--     proved about its value, and it adds no axiom.
--
-- Derived from handwritten_support/RiscvExtrasExecutable.lean of
-- riscv/sail-riscv (BSD-2-Clause).

import Sail.Sail
import THE_MODULE_NAME.Defs

open Sail
open Sail.ArchSem
open THE_MODULE_NAME

def print_bits (_ : String) (_ : BitVec n) : Unit := ()
def print_string (_ : String) (_ : String) : Unit := ()
def prerr_string (_: String) : Unit := ()
def putchar {T} (_: T ) : Unit := ()
def string_of_int (z : Int) := s!"{z}"

section defs

variable [Arch]

-- Platform definitions
section Effectful

variable {Register : Type} {RegisterType : Register → Type} [DecidableEq Register] [Hashable Register]

/-- Something the machine does not have. Reaching it is an error. -/
def outsideMachine {α} (what : String) : SailM α :=
  throwThe (Sail.Error exception) (.Assertion s!"outside the machine: {what}")

-- There is no terminal.
def plat_term_write {α} : α → SailM Unit := fun _ => outsideMachine "terminal write"
def plat_term_read : Unit → SailM String := fun _ => outsideMachine "terminal read"

-- Atomic load-reserved is not covered. Because a reservation can therefore
-- never be made, none is ever valid, and store-conditional always fails.
def load_reservation : BitVec Arch.addr_size → Nat → SailM Unit := fun _ _ => outsideMachine "load-reserved"
def match_reservation : BitVec Arch.addr_size → Bool := fun _ => false
def cancel_reservation : Unit → SailM Unit := fun _ => pure ()
def valid_reservation : Unit → Bool := fun _ => false

-- There is no processor-internal entropy source.
def get_16_random_bits : Unit → SailM (BitVec 16) := fun _ => outsideMachine "entropy source register"
def sys_enable_experimental_extensions : Unit → Bool := fun _ => false

end Effectful

-- Floating point: not specified.
opaque riscv_f16Add : BitVec 3 → BitVec 16 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f16Sub : BitVec 3 → BitVec 16 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f16Mul : BitVec 3 → BitVec 16 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f16Div : BitVec 3 → BitVec 16 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f32Add : BitVec 3 → BitVec 32 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f32Sub : BitVec 3 → BitVec 32 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f32Mul : BitVec 3 → BitVec 32 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f32Div : BitVec 3 → BitVec 32 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f64Add : BitVec 3 → BitVec 64 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f64Sub : BitVec 3 → BitVec 64 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f64Mul : BitVec 3 → BitVec 64 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f64Div : BitVec 3 → BitVec 64 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f16MulAdd : BitVec 3 → BitVec 16 → BitVec 16 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f32MulAdd : BitVec 3 → BitVec 32 → BitVec 32 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f64MulAdd : BitVec 3 → BitVec 64 → BitVec 64 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f16Sqrt : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 16)
opaque riscv_f32Sqrt : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f64Sqrt : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f16ToI32 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 32)
opaque riscv_f16ToUi32 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 32)
opaque riscv_i32ToF16 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 16)
opaque riscv_ui32ToF16 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 16)
opaque riscv_f16ToI64 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 64)
opaque riscv_f16ToUi64 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 64)
opaque riscv_i64ToF16 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 16)
opaque riscv_ui64ToF16 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 16)
opaque riscv_f32ToI32 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f32ToUi32 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_i32ToF32 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_ui32ToF32 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 32)
opaque riscv_f32ToI64 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 64)
opaque riscv_f32ToUi64 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 64)
opaque riscv_i64ToF32 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 32)
opaque riscv_ui64ToF32 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 32)
opaque riscv_f64ToI32 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 32)
opaque riscv_f64ToUi32 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 32)
opaque riscv_i32ToF64 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 64)
opaque riscv_ui32ToF64 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 64)
opaque riscv_f64ToI64 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f64ToUi64 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_i64ToF64 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_ui64ToF64 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 64)
opaque riscv_f16ToF32 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 32)
opaque riscv_f16ToF64 : BitVec 3 → BitVec 16 → (BitVec 5 × BitVec 64)
opaque riscv_f32ToF64 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 64)
opaque riscv_f32ToF16 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 16)
opaque riscv_f64ToF16 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 16)
opaque riscv_f64ToF32 : BitVec 3 → BitVec 64 → (BitVec 5 × BitVec 32)
opaque riscv_f32ToBF16 : BitVec 3 → BitVec 32 → (BitVec 5 × BitVec 16)
opaque riscv_f16Lt : BitVec 16 → BitVec 16 → (BitVec 5 × Bool)
opaque riscv_f16Lt_quiet : BitVec 16 → BitVec 16 → (BitVec 5 × Bool)
opaque riscv_f16Le : BitVec 16 → BitVec 16 → (BitVec 5 × Bool)
opaque riscv_f16Le_quiet : BitVec 16 → BitVec 16 → (BitVec 5 × Bool)
opaque riscv_f16Eq : BitVec 16 → BitVec 16 → (BitVec 5 × Bool)
opaque riscv_f32Lt : BitVec 32 → BitVec 32 → (BitVec 5 × Bool)
opaque riscv_f32Lt_quiet : BitVec 32 → BitVec 32 → (BitVec 5 × Bool)
opaque riscv_f32Le : BitVec 32 → BitVec 32 → (BitVec 5 × Bool)
opaque riscv_f32Le_quiet : BitVec 32 → BitVec 32 → (BitVec 5 × Bool)
opaque riscv_f32Eq : BitVec 32 → BitVec 32 → (BitVec 5 × Bool)
opaque riscv_f64Lt : BitVec 64 → BitVec 64 → (BitVec 5 × Bool)
opaque riscv_f64Lt_quiet : BitVec 64 → BitVec 64 → (BitVec 5 × Bool)
opaque riscv_f64Le : BitVec 64 → BitVec 64 → (BitVec 5 × Bool)
opaque riscv_f64Le_quiet : BitVec 64 → BitVec 64 → (BitVec 5 × Bool)
opaque riscv_f64Eq : BitVec 64 → BitVec 64 → (BitVec 5 × Bool)
opaque riscv_f16roundToInt : BitVec 3 → BitVec 16 → Bool → (BitVec 5 × BitVec 16)
opaque riscv_f32roundToInt : BitVec 3 → BitVec 32 → Bool → (BitVec 5 × BitVec 32)
opaque riscv_f64roundToInt : BitVec 3 → BitVec 64 → Bool → (BitVec 5 × BitVec 64)

-- Termination of extensionEnabled
instance : SizeOf extension where
  sizeOf := extension.ctorIdx

macro_rules | `(tactic| decreasing_trivial) => `(tactic| decide)
