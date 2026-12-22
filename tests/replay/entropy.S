# Bring up the entropy device, lend it one buffer of
# 16 bytes, wait until the device hands it back, read the bytes, and then do
# nothing forever.
#
# Two images are built from this file:
#
#   - the plain image (no symbols defined).
#   - the replay image (assembled with --defsym REPLAY=1): identical, except
#     that it powers QEMU off at the end so that a recorded run terminates.
#     The power-off device is outside the machine model.

    .option norvc
    .equ RNG,   0x10006000      # the entropy device's registers
    .equ DESC,  0x80001000      # descriptor table
    .equ AVAIL, 0x80002000      # driver area ("available" ring)
    .equ USED,  0x80003000      # device area ("used" ring)
    .equ BUF,   0x80004000      # the buffer that is lent

    .globl _start
_start:
    li    s0, RNG
    li    s1, DESC
    li    s2, AVAIL
    li    s3, USED
    li    s4, BUF

    # reset, then announce a driver: status 0, 1, 3
    sw    zero, 0x70(s0)
    li    t0, 1
    sw    t0, 0x70(s0)
    li    t0, 3
    sw    t0, 0x70(s0)

    # accept exactly one feature, "version 1", which is bit 32
    sw    zero, 0x24(s0)
    sw    zero, 0x20(s0)
    li    t0, 1
    sw    t0, 0x24(s0)
    sw    t0, 0x20(s0)
    li    t0, 11
    sw    t0, 0x70(s0)
    lw    t1, 0x70(s0)          # the device must still say 11

    # the queue's tables start out empty; RAM may hold anything before this
    sh    zero, 0(s2)
    sh    zero, 2(s2)
    sh    zero, 0(s3)
    sh    zero, 2(s3)

    # queue 0 with 4 entries, at the three table addresses
    sw    zero, 0x30(s0)
    li    t0, 4
    sw    t0, 0x38(s0)
    sw    s1, 0x80(s0)
    sw    zero, 0x84(s0)
    sw    s2, 0x90(s0)
    sw    zero, 0x94(s0)
    sw    s3, 0xa0(s0)
    sw    zero, 0xa4(s0)
    li    t0, 1
    sw    t0, 0x44(s0)

    # the device is live: status 15
    li    t0, 15
    sw    t0, 0x70(s0)

    # descriptor 0: 16 bytes at BUF that the device may write
    sd    s4, 0(s1)
    li    t0, 16
    sw    t0, 8(s1)
    li    t0, 2
    sh    t0, 12(s1)
    sh    zero, 14(s1)

    # offer it: slot 0 of the available ring names descriptor 0, index becomes 1
    sh    zero, 4(s2)
    li    t0, 1
    sh    t0, 2(s2)
    sw    zero, 0x50(s0)        # tell the device to look at queue 0

    # wait until the device has handed one buffer back
wait:
    lhu   t1, 2(s3)
    beqz  t1, wait

    lw    a2, 8(s3)             # how many bytes the device wrote
    lw    a3, 4(s3)             # which chain it returned
    ld    a0, 0(s4)             # the bytes
    ld    a1, 8(s4)

.ifdef REPLAY
    # power off (outside the model; the comparison stops before this store)
    li    t0, 0x100000
    li    t1, 0x5555
stop:
    sw    t1, 0(t0)
.endif
done:
    j     done
