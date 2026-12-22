# Limitations

What the description does not cover, and where it is known to be loose or
wrong. A theorem proved against this package says nothing beyond these
limits.

## The machine

- **One emulator, one configuration.** The description is of QEMU 11.1.0,
  machine `virt`, one core, started with `-bios none`, with exactly one
  network device, one block device and one entropy device, as listed in
  `RiscvVirt/Qemu.lean`. It is not a description of any real board.
- **Memory from 128 MiB to 2 GiB.**
- **The device tree names one memory region.** The start assumes the tree
  that QEMU leaves in memory names exactly one region, in one entry, and
  tells the truth about it. A machine that describes memory in pieces, or
  reserves parts of it, is outside the description.
- **No firmware before the image.**
- **No traps and no interrupts.** Anything other than a plainly completed
  instruction is undefined. Software must poll.
- **Only memory, the three devices, the timer counter and the clock can be
  reached.** Every other address is undefined: the serial port, the
  interrupt controller, the rest of the timer and of the clock, power-off.
- **No time in seconds.** The timer only moves forward; the processor's
  cycle and instruction counters may hold anything.
- **An instruction as one indivisible step is an argument in prose**
  (`RiscvVirt/Machine.lean`). It has a known gap, described there: it holds
  only for an instruction that makes at most one access to buffers that were
  offered to a device and not yet taken.
- **One piece of the official step function is repeated by hand**
  (`completesInstruction` in `RiscvVirt/Machine.lean`), to decide whether the
  next step is a plainly completed instruction. No theorem ties the copy to
  the official text.
- **Eight control registers are assumed to be zero before the reset.** What
  was compared with QEMU is the state after the reset, and only partly;
  `RiscvVirt/PowerOn.lean` lists what was and was not compared.
- **A few control registers read differently on QEMU.** `hvip` reads 128 on
  QEMU at the start and follows the timer line, where the description says
  zero. `tdata1`, `tinfo` and `vsstatus` hold other values. Reads of the
  performance counters 19 to 31 and of two context registers complete in the
  description and are refused by QEMU. The description is wrong for a
  program that reads these registers.

## The processor specification as generated

- **Extensions.** The specification is configured like the emulator; QEMU
  has four extensions the configuration lacks, and the configuration has
  none that QEMU lacks.
- **A known fault of the translation.** In four places, all in the condition
  of one floating-point instruction (FLI.H), "A or B, and also C" is
  translated as "A, or B and also C". The extensions involved are switched
  off in this configuration.
- **Short-circuit evaluation.** The Sail-to-Lean translation has been
  reported to evaluate both sides of a boolean operator where Sail evaluates
  the second only if needed. The generated text here uses the short-circuit
  operators, and was searched for plain operators whose right side has an
  effect; none was found. The search is by hand and must be repeated after
  every regeneration.
- **Lean 4.34.1**, because the support library under the generated
  specification has not moved further.

## The devices

- **One fixed set of features per device, and only split queues.** No
  indirect descriptors, no event index, no packed queues, no offloads.
  Anything else is undefined.
- **The disk is exactly 1 MiB and the network address is fixed.**
- **The disk reads and writes only.** No flush, no loss of power.
- **A device takes a whole chain in one step.** QEMU reads a chain entry by
  entry while the program runs. A program that rewrites a chain it has
  offered, before the device takes it, can see behaviour the description
  lacks. The description does not yet call that undefined.
- **A reset of the network device with a frame waiting** is described more
  strictly than QEMU behaves.
- **Device settings never change during a run.** A change of link state or
  disk size from QEMU's monitor is not covered.
- **A single queue cannot be switched off and set up again**, and the status
  register is written only in the standard order.
- **Driver rules.** Queues of at least two entries; no two requests in
  flight on the block device that touch a common sector when one of them
  writes; frames of at most 1,514 bytes; receive buffers with room for
  1,526 bytes.
- **Nothing is assumed about the bytes of the entropy device.** In
  particular not that they are unpredictable.

## The replays

- A replay covers the instructions and registers its program uses.
- A device's own steps are inferred from what the program read, not observed
  in QEMU. A description that is too strict about a device's own steps could
  go unnoticed.
- The script that turns a QEMU log into the Lean data is not yet part of
  this package.
