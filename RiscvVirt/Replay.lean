import RiscvVirt.Machine
import RiscvVirt.Qemu
import RiscvVirt.PowerOn
import RiscvVirt.ReplayData.Basic
import RiscvVirt.ReplayData.Entropy
import RiscvVirt.ReplayData.EntropyFlat
import RiscvVirt.ReplayData.EntropyLang
import RiscvVirt.ReplayData.Clock

/-!
# Replay: the machine model against QEMU

`ReplayData` holds a recording of QEMU executing a test program: the program
counter and all general registers before every instruction. This file starts
the machine model in the same state and steps it alongside the recording. The
build fails if they ever disagree.

What this shows: for this program, the processor specification joined to the
device model computes exactly what QEMU computes, instruction by
instruction, including what the three devices answer when read.

What it does not show: anything about instructions, registers or device
behaviour the program does not exercise.

Three things the model leaves open are filled in from what QEMU did. Where the
program reads the timer, the value QEMU returned is fed in as "time passes",
which fails if time would have to go backwards. Where a device acted on its
own, the recording names the device's steps, and each must be a step the
model allows at that moment. Where the program reads the lower half of the
wall clock, the recording first sets the clock to the value QEMU showed then.
-/

namespace RiscvVirt.Replay

open SailRV64

/-- Every register type has some value. Only used to build a starting point for this test. -/
instance (r : Register) : Inhabited (RegisterType r) := by
  cases r <;> exact inferInstance

/-- A general register, with the fact that it holds 64 bits. -/
abbrev XReg := { r : Register // RegisterType r = BitVec 64 }

/-- x1 to x31, in order. -/
def xregs : List XReg :=
  [⟨.x1, rfl⟩, ⟨.x2, rfl⟩, ⟨.x3, rfl⟩, ⟨.x4, rfl⟩, ⟨.x5, rfl⟩, ⟨.x6, rfl⟩, ⟨.x7, rfl⟩, ⟨.x8, rfl⟩,
   ⟨.x9, rfl⟩, ⟨.x10, rfl⟩, ⟨.x11, rfl⟩, ⟨.x12, rfl⟩, ⟨.x13, rfl⟩, ⟨.x14, rfl⟩, ⟨.x15, rfl⟩,
   ⟨.x16, rfl⟩, ⟨.x17, rfl⟩, ⟨.x18, rfl⟩, ⟨.x19, rfl⟩, ⟨.x20, rfl⟩, ⟨.x21, rfl⟩, ⟨.x22, rfl⟩,
   ⟨.x23, rfl⟩, ⟨.x24, rfl⟩, ⟨.x25, rfl⟩, ⟨.x26, rfl⟩, ⟨.x27, rfl⟩, ⟨.x28, rfl⟩, ⟨.x29, rfl⟩,
   ⟨.x30, rfl⟩, ⟨.x31, rfl⟩]

def getX (regs : Regs) (x : XReg) : Nat :=
  (cast x.2 (regs x.1)).toNat

def setX (regs : Regs) (x : XReg) (v : Nat) : Regs :=
  regs.set x.1 (cast x.2.symm (BitVec.ofNat 64 v))

def pc (m : Machine) : Nat :=
  (m.regs Register.PC : BitVec 64).toNat

/-- Do the model's program counter and registers x1 to x31 equal the recorded ones? -/
def agrees (m : Machine) (recordedPc : Nat) (recordedRegs : List Nat) : Bool :=
  pc m == recordedPc && xregs.map (getX m.regs) == recordedRegs.drop 1

def quiet : Choices := fun _ => 0

/--
Step the model alongside the recording. Returns the number of instructions on
which model and QEMU agreed, or a description of the first disagreement.
-/
def replay (m : Machine) (done : Nat) :
    List (Nat × Option Nat × List Move × List Nat) → Except String Nat
  | [] => .ok done
  | (recordedPc, timer, deviceSteps, recordedRegs) :: rest =>
    if !agrees m recordedPc recordedRegs then
      .error s!"after {done} instructions the model is at {pc m} with {xregs.map (getX m.regs)}, QEMU at {recordedPc} with {recordedRegs.drop 1}"
    else if rest.isEmpty then
      .ok done
    else
      let timed : Outcome Machine :=
        match timer with
        | none => pure m
        | some t =>
          if m.world.time ≤ t then do
            let (m, _) ← m.step qemuVirt (.time (t - m.world.time))
            pure m
          else .undefined "QEMU's timer went backwards"
      let withDevices (m : Machine) : Outcome Machine :=
        deviceSteps.foldlM (fun m move => do let (m, _) ← m.step qemuVirt move; pure m) m
      match (timed.bind fun m => withDevices m).bind fun m => m.step qemuVirt (.hart quiet) with
      | .ok (m, _) => replay m (done + 1) rest
      | .disabled => .error s!"after {done} instructions the model cannot step"
      | .undefined why => .error s!"after {done} instructions the model is undefined: {why}"

/-- RAM holding the program at its start and zero elsewhere. -/
def ramWith (image : List Nat) : Ram :=
  ({ base := qemuVirtRamBase, size := qemuRamSize, byte := fun _ => 0 } : Ram).write qemuVirtRamBase
    (image.map (BitVec.ofNat 8))

/--
The model at the moment QEMU enters the program, built the way
`Machine.isAtStart` says: every register zero before the reset, the reset,
the program in RAM, and the things left open set to what QEMU had: the
general registers as its start-up code left them and the pending interrupt
lines.
-/
def startLike (image : List Nat) (firstRegs : List Nat) (csrs : List (String × Nat)) :
    Outcome Machine := do
  let world := World.boot (ramWith image) qemuParams (fun _ => 0)
  let m ← Machine.powerOn qemuVirt (fun _ => default) world quiet (BitVec.ofNat 64 entryAddress)
  let regs := (xregs.zip (firstRegs.drop 1)).foldl (fun regs (x, v) => setX regs x v) m.regs
  let qemu (name : String) : BitVec 64 := BitVec.ofNat 64 ((csrs.lookup name).getD 0)
  ({ m with regs := regs } : Machine).enter (qemu "mip")

/-- The start value of the environment configuration register is the one QEMU recorded. -/
def envcfgAsRecorded (csrs : List (String × Nat)) : Bool :=
  csrs.lookup "menvcfg" == some qemuEnvcfg.toNat

#guard envcfgAsRecorded ReplayData.Basic.entryCsrs
#guard envcfgAsRecorded ReplayData.Entropy.entryCsrs
#guard envcfgAsRecorded ReplayData.EntropyFlat.entryCsrs
#guard envcfgAsRecorded ReplayData.EntropyLang.entryCsrs
#guard envcfgAsRecorded ReplayData.Clock.entryCsrs

def check (image : List Nat) (trace : List (Nat × Option Nat × List Move × List Nat))
    (csrs : List (String × Nat)) : Except String Nat :=
  match trace with
  | [] => .error "empty recording"
  | (_, _, _, firstRegs) :: _ =>
    match startLike image firstRegs csrs with
    | .ok m => replay m 0 trace
    | .disabled => .error "the model cannot be started"
    | .undefined why => .error s!"the model cannot be started: {why}"

/-- The whole recording of `tests/replay/basic.S` is reproduced: 135 instructions. -/
def basic : Except String Nat :=
  check ReplayData.Basic.image ReplayData.Basic.trace ReplayData.Basic.entryCsrs

#guard match basic with
  | .ok n => n == 135
  | .error _ => false

/--
The recording of `tests/replay/entropy.S` is reproduced: the entropy device
is brought up, lent a buffer, and hands it back filled, with the bytes QEMU's
device delivered.
-/
def entropy : Except String Nat :=
  check ReplayData.Entropy.image ReplayData.Entropy.trace ReplayData.Entropy.entryCsrs

#guard match entropy with
  | .ok n => n == 62
  | .error _ => false

/--
The recording of the same entropy program, this time assembled by an
assembler written in Lean, is reproduced, up to the moment the program
enters its final loop. QEMU was stopped from outside; the image contains no
instruction that exists only for the test.
-/
def entropyFlat : Except String Nat :=
  check ReplayData.EntropyFlat.image ReplayData.EntropyFlat.trace ReplayData.EntropyFlat.entryCsrs

#guard match entropyFlat with
  | .ok n => n == 59
  | .error _ => false

/--
The recording of the same entropy program, this time compiled by a compiler
written in Lean, is reproduced, up to the moment the
program enters its final loop. Again QEMU was stopped from outside.
-/
def entropyLang : Except String Nat :=
  check ReplayData.EntropyLang.image ReplayData.EntropyLang.trace ReplayData.EntropyLang.entryCsrs

#guard match entropyLang with
  | .ok n => n == 62
  | .error _ => false

/--
The recording of `tests/replay/clock.S` is reproduced: the two halves of the
wall clock, read twice. The upper half read after each lower half is the one
the device remembered when the lower half was read. 5 instructions, up to the
final loop; QEMU was stopped from outside.
-/
def clock : Except String Nat :=
  check ReplayData.Clock.image ReplayData.Clock.trace ReplayData.Clock.entryCsrs

#guard match clock with
  | .ok n => n == 5
  | .error _ => false

end RiscvVirt.Replay
