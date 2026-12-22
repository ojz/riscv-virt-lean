import RiscvVirt.Machine
import RiscvVirt.Smoke

/-!
# Sanity checks for the whole machine

These run a few instructions on the machine model and check the result. Like
`Smoke.lean`, they guard against slips in the specification; they prove
nothing about any software, and they do not show agreement with QEMU.
-/

namespace RiscvVirt.MachineSmoke

open SailRV64
open RiscvVirt.Smoke (isOk isUndefined params)

/-- Every register type has some value. Only used to build a starting point for these checks. -/
instance (r : Register) : Inhabited (RegisterType r) := by
  cases r <;> exact inferInstance

/-- Registers before reset, all holding their default value. -/
def blankRegs : Regs := fun _ => default

/-- No free choices are needed. -/
def quiet : Choices := fun _ => 0

def entry : Nat := qemuVirtRamBase

/-- 128 KiB of RAM holding the given 32-bit instructions at the entry address. -/
def ramWith (instructions : List Nat) : Ram :=
  ({ base := qemuVirtRamBase, size := 0x20000, byte := fun _ => 0 } : Ram).write entry
    (instructions.foldr (fun i acc => natToLe i 4 ++ acc) [])

def boot (instructions : List Nat) : Outcome Machine :=
  Machine.powerOn qemuVirt blankRegs (World.boot (ramWith instructions) params (fun _ => 0) 1000) quiet
    (BitVec.ofNat 64 entry)

def run (m : Machine) : Nat → Outcome Machine
  | 0 => pure m
  | n + 1 => do
    let (m, _) ← m.step qemuVirt (.hart quiet)
    run m n

def x (m : Machine) (r : Register) (h : RegisterType r = BitVec 64 := by rfl) : Nat :=
  (h ▸ m.regs r : BitVec 64).toNat

/--
    addi a0, zero, 42        a0 = 42
    addi a1, zero, 1
    slli a1, a1, 31          a1 = 0x80000000, the start of RAM
    sd   a0, 0x100(a1)       store a0 in RAM
    ld   a2, 0x100(a1)       load it back into a2
    lui  a3, 0x200c
    ld   a4, -8(a3)          read the timer
-/
def program : List Nat :=
  [0x02a00513, 0x00100593, 0x01f59593, 0x10a5b023, 0x1005b603, 0x0200c6b7, 0xff86b703]

#guard isOk (boot program)

-- After reset the processor is at the entry address.
#guard match boot program with
  | .ok m => x m .PC == entry
  | _ => false

-- Five instructions: the value went to RAM and came back.
#guard match (do let m ← boot program; run m 5) with
  | .ok m => x m .x12 == 42 && x m .x11 == 0x80000000 && x m .PC == entry + 20
      && m.world.ram.readLe (qemuVirtRamBase + 0x100) 8 == 42
  | _ => false

-- Time passes, then the timer is read: the processor sees the new value.
#guard match (do
    let m ← boot program
    let m ← run m 5
    let (m, _) ← m.step qemuVirt (.time 234)
    run m 2) with
  | .ok m => x m .x14 == 1234
  | _ => false

-- An instruction that traps is outside what software may rely on.
#guard isUndefined (do let m ← boot [0x00000000]; run m 1)

-- So is running off into memory that is not there: a store far outside RAM.
--    addi a1, zero, 1 ; slli a1, a1, 40 ; sd a0, 0(a1)
#guard isUndefined (do let m ← boot [0x00100593, 0x02859593, 0x00a5b023]; run m 3)

end RiscvVirt.MachineSmoke
