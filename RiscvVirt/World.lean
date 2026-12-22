import RiscvVirt.Device

/-!
# Bottom specification: everything outside the processor

`World` is RAM, the three devices, the timer and the wall clock. It offers:

* `World.busRead`: the processor reads physical memory.
* `World.afterRead`: what that read did to the world. Nothing, except for one
  register of the wall clock.
* `World.busWrite`: the processor writes physical memory.
* `World.act`: a device takes a step of its own, possibly exchanging data with
  the outside world.
* `World.tick`: time passes.
* `World.setClock`: the wall clock shows a new value.

The processor itself (the official RISC-V specification) is joined on later:
each of its memory accesses becomes one `busRead` or `busWrite`. Device steps
happen between instructions; `Machine.lean` says why that is enough.

## The lending rule

Memory lent to a device belongs to the device until it is handed back.
Software that touches it has broken the rules, and the result is `undefined`:

* software must not write memory a device may read or write;
* software must not read an output buffer before the device returns it;
* no two devices may be lent overlapping memory when one of them writes it.

This is what lets device steps be modelled as single, indivisible steps even
though a real device copies data while the processor keeps running.

## What is not here

Every physical address outside RAM and the three device windows is
`undefined`, with two exceptions: an 8-byte read of the timer counter, and
4-byte reads of the two halves of the wall clock. That leaves out the serial
port, the interrupt controller, the rest of the timer, the rest of the clock
device (its alarm, and setting the time), the firmware configuration device,
flash, PCI and the power-off device of the QEMU `virt` machine. Software
proved against this model never touches them.

## The wall clock

The clock gives the time of day as one number: nanoseconds since the start of
1970. It is read as two halves of 32 bits. So that the halves belong to the
same moment, the device remembers the upper half at the moment the lower half
is read, and a read of the upper half returns what was remembered. This is the
one place where a read changes the world (`afterRead`).

Nothing is assumed about the value. It comes from the outside world, and a
wall clock can be set: it may jump forwards or backwards (`setClock`).
-/

namespace RiscvVirt

/-- The three device windows on the machine. -/
inductive Slot where
  | net
  | blk
  | rng
  deriving DecidableEq

def Slot.all : List Slot := [.net, .blk, .rng]

/-- Where the device windows sit in physical memory. -/
structure Board where
  slotBase : Slot → Nat
  slotSize : Nat
  /-- Address of the 8-byte timer counter. -/
  timerAddr : Nat
  /-- Address of the lower half of the wall clock. The upper half is 4 bytes further. -/
  clockAddr : Nat

/--
The QEMU `virt` machine, version 11.1.0, started with a network, a block and
an entropy device in that order. Addresses were read from QEMU itself
(`info qtree`), not from documentation. RAM starts at 0x80000000. The address
of the clock was read from `info mtree` and from the source of the clock
device at that version.
-/
def qemuVirt : Board where
  slotBase
    | .net => 0x10008000
    | .blk => 0x10007000
    | .rng => 0x10006000
  slotSize := 0x200
  timerAddr := 0x200bff8
  clockAddr := 0x101000

def qemuVirtRamBase : Nat := 0x80000000

structure World where
  ram : Ram
  dev : Slot → Device
  /--
  The timer counter. The only thing the specification says about it is that
  it never goes backwards. How fast it runs is not specified. It is kept as an
  unbounded number and software reads its low 64 bits, so a read can be smaller
  than an earlier one once the counter passes 2^64.
  -/
  time : Nat
  /-- What the wall clock shows now: nanoseconds since the start of 1970. -/
  wall : Nat
  /-- The upper half of the wall clock as it was when the lower half was last read. -/
  wallHigh : Nat

namespace World

def setDev (w : World) (s : Slot) (d : Device) : World :=
  { w with dev := fun s' => if s' = s then d else w.dev s' }

/-- Collect a kind of region over every queue of every device. -/
def regions (w : World) (f : Queue → List Region) : List Region :=
  Slot.all.foldr (fun s acc => (w.dev s).queues.foldr (fun q acc => f q ++ acc) acc) []

/-- No device writes memory that another party (device or driver table) depends on. -/
def exclusive (w : World) : Bool :=
  let writes := w.regions Queue.deviceWrites
  let others := w.regions Queue.deviceReads ++ w.regions Queue.driverTables
  pairwiseDisjoint writes && writes.all fun a => others.all fun b => !a.overlaps b

/--
Is the range plain RAM that no device has a part in right now? That is: inside
RAM, and apart from every table of a ready queue and from every buffer and
descriptor that is lent to a device.
-/
def clear (w : World) (addr len : Nat) : Bool :=
  w.ram.contains addr len &&
    (w.regions Queue.deviceWrites ++ w.regions Queue.deviceReads ++ w.regions Queue.driverTables).all
      fun r => !r.overlaps ⟨addr, len⟩

def slotOf (b : Board) (addr len : Nat) : Option Slot :=
  Slot.all.find? fun s => decide (b.slotBase s ≤ addr ∧ addr + len ≤ b.slotBase s + b.slotSize)

/-- The processor reads `len` bytes of physical memory at `addr`. -/
def busRead (b : Board) (w : World) (addr len : Nat) : Outcome (List Byte) := do
  Outcome.require (len != 0) "empty read"
  if addr == b.timerAddr && len == 8 then
    pure (natToLe w.time 8)
  else if addr == b.clockAddr && len == 4 then
    pure (natToLe (w.wall % 2 ^ 32) 4)
  else if addr == b.clockAddr + 4 && len == 4 then
    pure (natToLe w.wallHigh 4)
  else if w.ram.contains addr len then do
    Outcome.require ((w.regions Queue.lentOutput).all fun r => !r.overlaps ⟨addr, len⟩)
      "software read an output buffer that is still lent to a device"
    pure (w.ram.read addr len)
  else
    match slotOf b addr len with
    | some s => (w.dev s).read (addr - b.slotBase s) len
    | none => .undefined "software read a physical address the specification does not cover"

/--
What a read does to the world. Nothing, with one exception: a read of the
lower half of the wall clock makes the device remember the upper half.
-/
def afterRead (b : Board) (w : World) (addr len : Nat) : World :=
  if addr == b.clockAddr && len == 4 then { w with wallHigh := w.wall / 2 ^ 32 % 2 ^ 32 } else w

/-- The processor writes `bytes` to physical memory at `addr`. -/
def busWrite (b : Board) (w : World) (addr : Nat) (bytes : List Byte) : Outcome World := do
  Outcome.require (!bytes.isEmpty) "empty write"
  if w.ram.contains addr bytes.length then do
    Outcome.require
      ((w.regions Queue.deviceWrites ++ w.regions Queue.deviceReads).all fun r => !r.overlaps ⟨addr, bytes.length⟩)
      "software wrote memory that is lent to a device"
    pure { w with ram := w.ram.write addr bytes }
  else
    match slotOf b addr bytes.length with
    | some s => do
      let d ← (w.dev s).write w.ram (addr - b.slotBase s) bytes
      let w := w.setDev s d
      Outcome.require w.exclusive "a queue table overlaps memory a device writes"
      pure w
    | none => .undefined "software wrote a physical address the specification does not cover"

/-- The device in slot `s` takes the step `a`. Returns what the outside world observes. -/
def act (w : World) (s : Slot) (a : Action) : Outcome (World × List Event) := do
  let (d, ram, events) ← (w.dev s).act w.ram a
  let w := { w with ram := ram }.setDev s d
  Outcome.require w.exclusive "memory lent to a device overlaps memory another party depends on"
  pure (w, events)

/-- Time passes: the timer counter moves forward by `d`, which may be zero. -/
def tick (w : World) (d : Nat) : World :=
  { w with time := w.time + d }

/-- The wall clock shows a new value. Any value: a wall clock can be set, in either direction. -/
def setClock (w : World) (t : Nat) : World :=
  { w with wall := t }

/-- The world at power-on: every device reset; RAM, disk, timer and clock as given. -/
def boot (ram : Ram) (params : Slot → Params) (disk : Nat → Byte) (time : Nat := 0)
    (wall : Nat := 0) (wallHigh : Nat := 0) : World where
  ram := ram
  dev s := Device.fresh (params s) (if s = .blk then disk else fun _ => 0)
  time := time
  wall := wall
  wallHigh := wallHigh

/-- The configuration is one this model is meant for. -/
def wellFormed (params : Slot → Params) : Bool :=
  (params .net).kind == .net && (params .blk).kind == .blk && (params .rng).kind == .entropy
    && Slot.all.all fun s => (params s).wellFormed

end World

end RiscvVirt
