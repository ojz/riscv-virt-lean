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
  tells the truth about it. A machine that describes memory in pieces is
  outside the description. Reservations in the tree are not read: memory a
  tree reserves is treated as ordinary memory. With QEMU and no firmware
  nothing is reserved.
- **No firmware before the image.**
- **No traps and no interrupts.** Anything other than a plainly completed
  instruction is undefined. Software must poll.
- **Only memory, the three devices, the timer counter and the clock can be
  reached.** Every other address is undefined: the serial port, the
  interrupt controller, the rest of the timer and of the clock, power-off.
- **No time in seconds.** The timer only moves forward and is read as its
  low 64 bits; the wall clock may jump to any value; the processor's cycle
  and instruction counters may hold anything.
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

- **One fixed set of features per device (the disk may add flush), and only
  split queues.** No
  indirect descriptors, no event index, no packed queues, no offloads.
  Anything else is undefined.
- **The disk is exactly 1 MiB and the network address is fixed.**
- **The disk reads, writes and flushes; there is no loss of power.** The
  description records what the last successful flush secured, but nothing
  in it loses power, so no statement here says what survives one. What is
  permanent without a flush is not claimed. The recorded content is too
  generous in two cases and must not be read as a guarantee: a write
  answered while a flush is still outstanding is counted as flushed, and a
  successful flush after a failed one is counted as flushing everything.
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
- **Driver rules.** At most one chain fewer than the queue has slots may
  be offered, or returned and not yet read, at any moment: the model lets
  the device scribble over the slot it will fill next, which no real device
  does to an unread entry (see `Action.scribble`). All memory lent to the
  devices must be pairwise disjoint, also within one chain. The driver
  zeroes the ring indices before a queue is made ready. No two requests in
  flight on the block device touch a common sector when one of them writes.
  Transmitted frames have 14 to 1,514 bytes; a received frame may have any
  length that fits, also less than an Ethernet header; receive buffers have
  room for 1,526 bytes. An interrupt may be flagged at any time or never, so
  a driver polls.
- **That a machine at the start exists is not shown here.** The start
  conditions of `PowerOn.lean` are a predicate; a statement proved from
  them is empty if nothing satisfies them. The replays show that the
  recorded QEMU runs fit the conditions that the replay checks, not all
  of them.
- **Nothing is assumed about the bytes of the entropy device.** In
  particular not that they are unpredictable.

## The replays

- A replay covers the instructions and registers its program uses.
- A device's own steps are inferred from what the program read, not observed
  in QEMU. A description that is too strict about a device's own steps could
  go unnoticed.
- The script that turns a QEMU log into the Lean data is not yet part of
  this package.
