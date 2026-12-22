import RiscvVirt.Machine
import RiscvVirt.Qemu
import RiscvVirt.Fdt

/-!
# Bottom specification: the moment software starts

Theorems about an image begin with "for every state the machine can be
in when the image starts". This file says which states those are. It
describes how QEMU 11.1.0 starts, not everything the RISC-V specification
would permit after a reset.

Fixed:

* RAM begins where QEMU puts it, and the image lies at its start.
* RAM has some size from 128 MiB to 2 GiB (`minRamSize`, `maxRamSize`). The
  size is not otherwise fixed: QEMU is started with the size its user asks
  for, and every theorem must hold for each of them. The upper limit is what
  the processor description is configured for; from 3 GiB on, QEMU also puts
  the device tree beyond the addresses the bus of this model reaches.
* At the first instruction of the image, general register x11 (also called
  a1) holds an address, and a flattened device tree lies in RAM there. This
  is how QEMU hands the tree to the software it starts; measured on QEMU
  11.1.0 on 4 December 2026 for several sizes of RAM. Where in RAM the tree
  lies is NOT fixed (QEMU puts it near the top). See `Ram.treeAt`.
* The tree tells the truth about RAM. Read by the description of the format
  in `RiscvVirt/Fdt.lean`, the tree names exactly one region of memory,
  in one entry, and that region begins where RAM begins and has the size RAM
  has. Nothing else about the content of the tree is fixed. If QEMU is
  started with options that make it describe memory in several regions, this
  assumption is false for that start, and the theorems do not speak about it.
* The three devices are freshly reset and are the ones measured in `Qemu.lean`.
* The processor has been through the official reset and is about to execute
  the first instruction of the image, in machine mode.
* Eight control registers that the official reset does not set from scratch
  hold zero before it: interrupt pending, enable and delegation, the
  instruction-counter configuration, and the memory-protection configuration
  and addresses. See `Regs.isBeforeReset`.
* The machine environment configuration register holds the value QEMU starts
  with, which differs from the official reset value. See `qemuEnvcfg`.

Left open, so that every theorem must hold for all of them:

* every byte of RAM outside the image and outside the device tree, and
  everything in the tree except what is said above;
* where the tree lies. In particular it is NOT promised that the tree lies
  clear of whatever memory the program uses for itself: a program that reads
  the tree must find that out, from the address in x11 and the length the
  tree's header names;
* the content of the disk;
* the timer value;
* every other register before the reset. The reset leaves most of them alone,
  among them all general registers (QEMU's start-up code leaves values in
  some of them; only x11 is spoken for, above), the floating-point and vector
  registers, and the counters;
* which interrupt lines are pending (on QEMU the timer line is, from the start).

## Why eight registers are fixed

The RISC-V specification leaves most of the processor's state unspecified at
reset, and a processor step consults some of that state: whether an interrupt
is pending and enabled, whether memory protection forbids an access. With
arbitrary values there, the first instruction could trap, and "the image never
reaches `undefined`" would be false.

The eight are exactly the registers that the reset followed by ordinary
instructions reads without their having been written first, apart from the
instruction counter, which may hold anything. This was measured by recording
every register read of the reset and of the first recorded program. What was
compared with QEMU is the state AFTER the reset: the replay test starts the
model from a state with these eight at zero and compares what the reset makes
of it with QEMU at the first instruction of the image. That comparison is
partial. The interrupt lines pending at entry are not compared but taken
from QEMU's log (the replay raises in the model the lines QEMU shows), and
the environment configuration constant is checked against that log. Compared
are the control registers that the recorded
program `tests/replay/basic.S` reads into general registers, where the
replay compares them. Not compared: of the eight zero assumptions, `hvip`,
`minstretcfg`, `pmpcfg2` and `pmpaddr1` to `pmpaddr15`; and of what the reset
sets, `mseccfg` and the state-enable registers. (QEMU's own state before its
start-up code runs was not compared, and its monitor shows a delegation
register that is not zero there; that moment is not part of this model.)

Software that wants to be independent of this must write these registers in
its first instructions.

## An image that reaches the tree

The image may be as long as RAM. QEMU puts the tree a little below the end
of RAM, so an image long enough to reach that place has no real start: the
bytes there cannot be both the image and the tree. The description does not
forbid such an image; it is consistent for it only with the tree somewhere
QEMU would not put it, so the theorems then say nothing about a real run.
-/

namespace RiscvVirt

open SailRV64

/-- Where execution of the image begins: the start of RAM. -/
def entryAddress : Nat := qemuVirtRamBase

/-- The least RAM the machine may have: 128 MiB. -/
def minRamSize : Nat := 0x8000000

/-- The most RAM the machine may have: 2 GiB. -/
def maxRamSize : Nat := 0x80000000

/--
The length that the header of a device tree at address `a` names for the
whole tree: bytes 4 to 7 of the tree, most significant first.
-/
def Ram.treeLen (r : Ram) (a : Nat) : Nat := beToNat (r.read (a + 4) 4)

/--
A device tree lies in RAM at address `a` and tells the truth about RAM.

The bytes of the tree, as many as its header names, lie inside RAM. Read as
the format `Parse.fdtMemory` (`RiscvVirt/Fdt.lean`) they are accepted, and
the result says: there is exactly one `reg` property among the memory nodes;
its value is exactly one entry long (four bytes for each address cell and
each size cell); the base it names is where RAM begins and the size it names
is the size of RAM.
-/
def Ram.treeAt (r : Ram) (a : Nat) : Prop :=
  r.contains a (r.treeLen a) = true ∧
  ∃ s : Parse.PS, Parse.Fmt2.parse Parse.fdtMemory (r.read a (r.treeLen a)) = some s ∧
    s.sl Parse.Fdt.regCount = 1 ∧
    s.sl Parse.Fdt.regLen = 4 * (s.sl Parse.Fdt.acells + s.sl Parse.Fdt.scells) ∧
    s.sl Parse.Fdt.base = r.base ∧
    s.sl Parse.Fdt.size = r.size

/--
Everything outside the processor, at the moment the image starts; `tree` is
the address at which the device tree lies.
-/
def World.isAtStart (image : List Byte) (tree : Nat) (w : World) : Prop :=
  w.ram.base = qemuVirtRamBase ∧
  minRamSize ≤ w.ram.size ∧
  w.ram.size ≤ maxRamSize ∧
  image.length ≤ w.ram.size ∧
  w.ram.read qemuVirtRamBase image.length = image ∧
  w.ram.treeAt tree ∧
  ∃ disk : Nat → Byte,
    w.dev .net = Device.fresh (qemuParams .net) (fun _ => 0) ∧
    w.dev .blk = Device.fresh (qemuParams .blk) disk ∧
    w.dev .rng = Device.fresh (qemuParams .rng) (fun _ => 0)

/--
The registers just before the reset: eight control registers hold zero, and
nothing is said about any other register.

In order: interrupts pending, interrupts enabled, interrupts delegated to
supervisor mode, interrupts delegated to a guest, guest interrupts pending,
the configuration of the instruction counter, and the 64 configuration bytes
and 64 addresses of physical memory protection.
-/
def Regs.isBeforeReset (regs : Regs) : Prop :=
  (regs Register.mip : BitVec 64) = 0 ∧
  (regs Register.mie : BitVec 64) = 0 ∧
  (regs Register.mideleg : BitVec 64) = 0 ∧
  (regs Register.hideleg : BitVec 64) = 0 ∧
  (regs Register.hvip : BitVec 64) = 0 ∧
  (regs Register.minstretcfg : BitVec 64) = 0 ∧
  (regs Register.pmpcfg_n : Vector (BitVec 8) 64) = Vector.replicate 64 0 ∧
  (regs Register.pmpaddr_n : Vector (BitVec 64) 64) = Vector.replicate 64 0

/--
The machine environment configuration register as QEMU 11.1.0 has it at
start. The official reset clears this register; QEMU starts with one bit set
(hardware updating of page-table accessed and dirty bits). The replay test
found the difference.
-/
def qemuEnvcfg : BitVec 64 := 0x2000000000000000

/--
After the reset: the machine environment configuration register takes QEMU's
start value, and the interrupt lines take the given values.
-/
def Machine.enter (m : Machine) (lines : BitVec 64) : Outcome Machine := do
  let m : Machine := { m with regs := m.regs.set Register.menvcfg qemuEnvcfg }
  let (m, _) ← m.step qemuVirt (.pending lines)
  pure m

/--
`m` is a state in which the image can start: some world as above with the
device tree at some address, some register contents before the reset with
the eight control registers zero, the official reset, a jump to the image,
QEMU's environment configuration, and any interrupt lines; and in `m`, the
state at the first instruction, register x11 holds the address of the tree.
The register is stated on `m` because that is where it was measured.
-/
def Machine.isAtStart (image : List Byte) (m : Machine) : Prop :=
  ∃ (world : World) (regs : Regs) (c : Choices) (afterReset : Machine) (lines : BitVec 64) (tree : Nat),
    world.isAtStart image tree ∧
    regs.isBeforeReset ∧
    Machine.powerOn qemuVirt regs world c (BitVec.ofNat 64 entryAddress) = .ok afterReset ∧
    afterReset.enter lines = .ok m ∧
    (m.regs Register.x11 : BitVec 64) = BitVec.ofNat 64 tree

end RiscvVirt
