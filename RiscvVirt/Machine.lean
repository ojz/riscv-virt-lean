import SailRV64
import SailRV64.Step
import RiscvVirt.World
import RiscvVirt.Axioms

/-!
# Bottom specification: the whole machine

This file joins the processor to everything outside it.

The processor is the official RISC-V specification (`SailRV64`, generated from
Sail, see `model/`). That specification describes one instruction as a
sequence of elementary effects: read a register, write a register, read
memory, write memory, make a free choice. Here each effect is given its
meaning on this machine:

* registers live in `Machine.regs`;
* every memory access goes through `World.busRead` or `World.busWrite`, so it
  reaches RAM, a device, or `undefined`;
* a free choice is taken from the step's `Choices`, so that every choice the
  specification allows is covered by some step;
* an error inside the specification is `undefined`.

## What software may rely on

The machine promises less than the official specification, on purpose:

* **Only completed instructions.** If the next step is anything other than
  "fetch an instruction and complete it" (a trap, an interrupt, waiting, a
  debug trigger), the result is `undefined`. QEMU and the specification need
  then only agree on instructions that both simply execute.
* **Pending interrupts are unknown.** The environment may set the pending
  bits at will. Software that enables interrupts therefore reaches `undefined`.
* **Counters are unknown.** The cycle and instruction counters may hold
  anything; QEMU derives them from the host clock.
* **The timer only moves forward.** Nothing is said about how fast, and a
  read gives its low 64 bits. The wall clock may be set to any value, also an
  earlier one.
* **One shared access per instruction, and it comes last.** See below.

The transition itself is always the official `try_step`, unchanged. The
restrictions above only decide when its result may be relied on.

## Why an instruction is one indivisible step

A real device keeps running while the processor is in the middle of an
instruction: between fetching the instruction and the memory access the
instruction makes, a device may take a step. The model nevertheless lets
devices, time and the environment act only between instructions. One rule
makes that sound:

> Within one instruction, once a memory access touches anything other than
> RAM that no device has a part in at that moment, the instruction makes no
> further memory access. Otherwise the result is `undefined`.

"RAM that no device has a part in" is `World.clear`. It leaves out the device
registers, the timer, the wall clock, the tables of every queue that is
ready, and every buffer and descriptor lent to a device.

The argument. A device step reads and writes RAM only inside the memory that
devices have a part in just before the step (`Queue.deviceWrites`,
`Queue.deviceReads`, `Queue.driverTables`), and it does not depend on anything
else in RAM. So a device step and an access to clear RAM do not see each
other: done in either order, both give the same results.

Now take what really happens during one instruction: access 1, some device
steps, access 2, more device steps, and so on up to the last access. Compare
it with the history in which all those device steps happen first and the
instruction then runs undisturbed. That history is one the model has. In it,
the rule says every access but the last touches clear RAM only. Going through
the device steps from the first to the last, each one can therefore be moved
in front of the accesses that came before it without changing any result, and
the two histories end in the same state. Time passing inside an instruction,
and the wall clock showing a new value inside an instruction, are covered the
same way, because reading the timer or the clock is not a clear access.

So if a program never reaches `undefined` in this model, then whatever happens
with devices acting inside its instructions also happens, with the same
result, in a history of this model. This argument is prose. It is not checked
by machine, and it is part of what is trusted.

A known gap in it. A device step can
enlarge the memory that devices have a part in: when a device takes a chain
the program has offered (`Queue.pop`), the chain's buffers stop being clear.
Until then they count as clear. So this can happen: an instruction reads an
offered buffer, the device takes the chain, fills the buffer and hands it
back, and the same instruction then reads the buffer a second time. Neither
the history with the device steps first nor the one with the instruction
first gives that result, and the rule does not call it `undefined`. The
conclusion above is therefore claimed only for an instruction that makes at
most one access to the buffers of chains offered and not yet taken, its fetch
counted: for such an instruction, the device steps before that access are
moved to the front as above, and those after it are moved behind the
instruction. Code meets that if it makes at most one aligned data access per
instruction and none of it lies in a buffer offered to a device. The rule itself is not
yet narrowed to say so.
-/

namespace RiscvVirt

open Sail Sail.ArchSem
open SailRV64 SailRV64.Functions

/-- The content of every register of the processor, including control registers. -/
def Regs := (r : Register) → RegisterType r

def Regs.set (regs : Regs) (r : Register) (v : RegisterType r) : Regs :=
  fun r' => if h : r' = r then h ▸ v else regs r'

/-- The machine: the processor's registers, and everything outside the processor. -/
structure Machine where
  regs : Regs
  world : World

/--
Everything the processor specification leaves open during one step: the
values it asks for without saying what they are, in the order it asks.
-/
abbrev Choices := Nat → Nat

/-- Bookkeeping while one instruction is being interpreted. -/
structure Run where
  regs : Regs
  world : World
  choice : Choices
  choicesUsed : Nat
  /-- An access of this instruction has touched something other than clear RAM. -/
  shared : Bool

abbrev HartM := StateT Run Outcome

def outcome (o : Outcome α) : HartM α := StateT.lift o

/--
The rule that makes an instruction one indivisible step: after an access that
touched anything other than clear RAM, the instruction makes no further access.
-/
def touch (addr len : Nat) : HartM Unit := do
  let s ← get
  outcome (Outcome.require (!s.shared)
    "an instruction accessed memory again after touching a device, the timer, the clock, or memory a device has a part in")
  set { s with shared := !s.world.clear addr len }

/-- The meaning of one elementary effect of the processor specification. -/
def effect (b : Board) : (eff : InstructionEffect) → HartM eff.ret
  | .regRead reg _ => do
    pure ((← get).regs reg)
  | .regWrite reg _ value =>
    modify fun s => { s with regs := s.regs.set reg value }
  | .memRead req => do
    outcome (Outcome.require (req.numTag == 0) "tagged memory access")
    touch req.address.toNat req.size
    let s ← get
    let bytes ← outcome (s.world.busRead b req.address.toNat req.size)
    set { s with world := s.world.afterRead b req.address.toNat req.size }
    pure (.ok (BitVec.ofNat (8 * req.size) (leToNat bytes), BitVec.zero req.numTag))
  | .memWrite req value _ => do
    outcome (Outcome.require (req.numTag == 0) "tagged memory access")
    touch req.address.toNat req.size
    let s ← get
    let world ← outcome (s.world.busWrite b req.address.toNat (natToLe value.toNat req.size))
    set { s with world := world }
    pure (.ok ())
  | .getCycleCount => outcome (.undefined "the specification asked for a cycle count")
  | .memWriteAnnounce _ => pure ()
  | .barrier _ => pure ()
  | .cacheOp _ => pure ()
  | .tlbOp _ => pure ()
  | .clockCycle => pure ()
  | .translationStart _ => pure ()
  | .translationEnd _ => pure ()
  | .archException _ => pure ()
  | .returnException => pure ()
  | .printMessage _ => pure ()

/--
A value the specification leaves open, below `n`.

If the specification asks for a value among zero options, the result is
`undefined`, not `disabled`. Otherwise the processor could not step at all
under any choice, the machine would be stuck in the model while the real
machine carries on, and whatever a program did next would never be examined.
-/
def choose (n : Nat) : HartM (Fin n) := do
  let s ← get
  if h : 0 < n then
    set { s with choicesUsed := s.choicesUsed + 1 }
    pure ⟨s.choice s.choicesUsed % n, Nat.mod_lt _ h⟩
  else
    outcome (.undefined "the processor specification asked for a value among zero options")

/-- Run a piece of the processor specification on this machine. -/
def interpret (b : Board) : SailM α → HartM α :=
  FreeM.liftM fun
    | .inl (.error err) => outcome (.undefined s!"the processor specification stopped: {err.print}")
    | .inl (.ok eff) => effect b eff
    | .inr n => choose n

/--
Would the next step fetch an instruction and complete it, with nothing else
happening? This repeats the opening of the official `try_step` and looks at
what kind of step it turns out to be.
-/
def completesInstruction : SailM Bool := do
  update_mip ()
  writeReg Register.minstret_increment (← should_inc_minstret (← readReg Register.cur_privilege))
  match (← readReg Register.hart_state) with
  | .HART_ACTIVE () =>
    match (← run_hart_active 0) with
    | .Step_Execute (.Retire_Success (), _) => pure true
    | _ => pure false
  | _ => pure false

namespace Machine

def start (m : Machine) (c : Choices) : Run :=
  { regs := m.regs, world := m.world, choice := c, choicesUsed := 0, shared := false }

/--
The processor executes one instruction. First a trial run decides whether the
step is a plain completed instruction; if so, the official step is taken.
-/
def execute (b : Board) (m : Machine) (c : Choices) : Outcome Machine := do
  let (plain, _) ← (interpret b completesInstruction).run (m.start c)
  Outcome.require plain
    "the processor did not simply complete an instruction (trap, interrupt, wait or debug trigger)"
  let (_, s) ← (interpret b (try_step 0 true)).run (m.start c)
  pure { regs := s.regs, world := s.world }

/--
The interrupt-pending bits that are driven from outside the processor and that
this model does not determine: machine timer (bit 7), supervisor external
(bit 9) and machine external (bit 11). The machine software bit is not among
them: the processor specification recomputes it on every step, and on this
machine nothing can raise it.
-/
def outsidePending : BitVec 64 := 0xA80#64

end Machine

/-- One step of the whole machine. -/
inductive Move where
  /-- The processor executes one instruction. -/
  | hart (c : Choices)
  /-- A device takes a step of its own. -/
  | device (slot : Slot) (a : Action)
  /-- Time passes. -/
  | time (d : Nat)
  /-- The cycle and instruction counters take new, arbitrary values. -/
  | counters (cycle instret : BitVec 64)
  /-- The interrupt lines into the processor take new, arbitrary values. -/
  | pending (bits : BitVec 64)
  /-- The wall clock shows a new, arbitrary value. -/
  | clock (t : Nat)

namespace Machine

def step (b : Board) (m : Machine) : Move → Outcome (Machine × List Event)
  | .hart c => do
    let m ← m.execute b c
    pure (m, [])
  | .device slot a => do
    let (world, events) ← m.world.act slot a
    pure ({ m with world := world }, events)
  | .time d =>
    let world := m.world.tick d
    pure ({ m with world := world }, [.time world.time])
  | .counters cycle instret =>
    pure ({ m with regs := (m.regs.set Register.mcycle cycle).set Register.minstret instret }, [])
  | .pending bits =>
    let mip : BitVec 64 := m.regs Register.mip
    pure ({ m with regs := m.regs.set Register.mip ((mip &&& ~~~outsidePending) ||| (bits &&& outsidePending)) }, [])
  | .clock t => pure ({ m with world := m.world.setClock t }, [.clock t])

/--
The official reset, applied to registers that may hold anything, followed by
a jump to `entry`. This is the state in which software starts.

`regs` are the register contents before reset: nothing is assumed about them.
`world` is RAM, devices and timer at that moment.
-/
def powerOn (b : Board) (regs : Regs) (world : World) (c : Choices) (entry : BitVec 64) :
    Outcome Machine := do
  let reset : SailM Unit := do
    sail_model_init ()
    init_model ""
    writeReg Register.PC entry
  let (_, s) ← (interpret b reset).run (({ regs := regs, world := world } : Machine).start c)
  pure { regs := s.regs, world := s.world }

end Machine

/-!
The machine definition itself rests on nothing but Lean's three standard
axioms. In particular the generated processor specification declares none.
-/
#only_standard_axioms Machine.step
#only_standard_axioms Machine.powerOn

end RiscvVirt
