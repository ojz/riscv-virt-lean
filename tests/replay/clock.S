# Replay test: reading the wall clock.
#
# The clock of the QEMU virt machine (a Goldfish RTC at 0x101000) shows
# nanoseconds since the start of 1970, read as two 32-bit halves: the lower
# half at 0x101000, the upper half at 0x101004. Reading the lower half makes
# the device remember the upper half of that same moment, and reading the
# upper half returns what was remembered.
#
# The program reads both halves, twice in a row, then loops forever. QEMU is
# stopped from outside. See tools/replay.py for how the clock values QEMU
# returned become moves of the model.

    .option norvc
    .globl _start
_start:
    lui   t0, 0x101             # t0 = 0x101000, the wall clock
    lwu   a0, 0(t0)             # lower half
    lwu   a1, 4(t0)             # upper half, as remembered
    lwu   a2, 0(t0)             # lower half again
    lwu   a3, 4(t0)             # upper half again
1:  j     1b                    # final loop, at 0x80000014
