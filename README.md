# riscv-virt-lean

A description in Lean 4 of the machine that QEMU calls `virt`: one 64-bit
RISC-V processor, memory, three virtio devices (network, block, entropy), a
timer counter and a wall clock. It is meant as the ground that proofs about
bare-metal software stand on: a theorem says "this image, started on this
machine, never leaves what the description covers", and this package is what
"this machine" means.

Nothing in this package is proved about any program. It holds definitions,
and the evidence that the definitions agree with the emulator.

## What is in it

- **The processor.** The official RISC-V specification, written in Sail and
  translated to Lean by the Sail compiler. It is generated, committed, and
  never edited by hand (`model/Sail_RV64`). `model/generate.sh` regenerates
  it from pinned sources.
- **The machine around it** (`RiscvVirt/`): memory, the virtio queues and
  devices behind the MMIO transport, the bus, the timer and the clock, and
  the join of all of that with the processor. A step of the processor is
  always the official step function, unchanged.
- **The start** (`RiscvVirt/PowerOn.lean`): which states the machine can be in
  when an image begins to run, for any memory size from 128 MiB to 2 GiB,
  with the device tree that QEMU leaves in memory.
- **Format descriptions** (`RiscvVirt/Format.lean`, `RiscvVirt/Fdt.lean`):
  what it means to read the memory size from a flattened device tree.
- **Replays** (`RiscvVirt/Replay.lean`, `RiscvVirt/ReplayData/`): recordings
  of QEMU executing test programs, and a check, run at every build, that the
  description computes the same program counter and registers at every
  instruction.
- **A build rule** (`RiscvVirt/Axioms.lean`): `#only_standard_axioms name`
  fails the build if a theorem rests on anything but Lean's three standard
  axioms.

## How the description is kept honest

Three rules run through every file.

1. **Undefined instead of a guess.** Every step returns one of three
   outcomes: it happens, it cannot happen now, or it is *undefined*. Wherever
   the real behaviour is unknown, or software has broken a rule the
   description relies on, the outcome is undefined, and a proof about a
   program must show that this is never reached.
2. **Every choice a device has is allowed.** When a device takes a buffer, in
   what order it returns buffers, what bytes arrive from outside, whether an
   interrupt line is raised: each is a free choice, and a theorem must hold
   for all of them.
3. **Measured, not read from documentation.** Facts about QEMU come from
   QEMU itself, at version 11.1.0: its monitor, its device tree, its source,
   or a recorded run. Where the virtio standard and a measurement differ, the
   description follows the measurement or says undefined.

The description promises less than the official specification, on purpose:
anything other than a plainly completed instruction (a trap, an interrupt, a
wait) is undefined. `RiscvVirt/Machine.lean` explains this, and also why an
instruction may be treated as one indivisible step although devices act
while it runs. That explanation is an argument in prose. It is trusted, not
checked.

## What the replays show, and what they do not

Each replay starts the description in the state QEMU was in at the first
instruction of a test program, and steps it beside the recording. The build
fails at the first disagreement. Five programs are replayed; they cover
arithmetic, loads and stores of every width, a control register, the
registers of all three devices, a complete exchange with the entropy device,
and the wall clock.

A replay shows agreement for the instructions and device registers its
program uses, and for nothing else. A device's own steps are not observed in
QEMU: they are inferred from what the program read afterwards.

## Building

    lake build

needs Lean 4.34.1 (`lean-toolchain`) and nothing else: the Sail compiler is
not needed to build. The first build takes about twenty minutes, most of it
the processor specification.

To regenerate the processor specification, inside Linux:

    bash model/setup-sail.sh     # once: builds the Sail compiler at a pinned commit
    bash model/generate.sh

The recordings were made with QEMU 11.1.0 in the configuration given in
`RiscvVirt/Qemu.lean`, with `-accel tcg,one-insn-per-tb=on -d cpu,nochain`,
and turned into Lean data by a script. The sources of three test programs
are in `tests/replay/`.

## Reading order

`Basic`, `Virtqueue`, `Device`, `World`, `Machine`, `Qemu`, `PowerOn`, then
`Format` and `Fdt`. Every file opens with a description in prose. `Smoke`
and `MachineSmoke` hold small checks that guard against slips in the
definitions.

## Limitations

See [LIMITATIONS.md](LIMITATIONS.md). Read it before relying on anything
here.

## Sources

- The RISC-V Sail model, <https://github.com/riscv/sail-riscv>, at the commit
  named in `model/generate.sh` (BSD 2-Clause).
- The Sail compiler and its Lean support library,
  <https://github.com/rems-project/sail> and
  <https://github.com/rems-project/lean-sail>.
- OASIS Virtual I/O Device (VIRTIO) Version 1.2, Committee Specification 01.
- Devicetree Specification, release v0.4.
- QEMU 11.1.0.

## Licence

The files of this repository are under the Apache License, Version 2.0; see
`LICENSE`.

The generated processor description under `model/Sail_RV64/` is derived from
the RISC-V Sail model and stays under that model's BSD two-clause licence;
its text and copyright notice are in `model/LICENCE-sail-riscv`. The same
holds for the parts of `model/config.json` taken from that model.
