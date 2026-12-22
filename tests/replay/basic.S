# Replay test: a program run on QEMU and on the machine model.
# After every instruction the two must agree on the program counter and on
# all 31 general registers. See RiscvVirt/Replay.lean.
#
# It exercises arithmetic, a loop, multiplication and division, loads and
# stores of every width, a control register, compressed instructions, the
# timer, and the identification registers of the three virtio devices.

    .option norvc
    .globl _start
_start:
    li    a0, 42
    li    a1, 1
    slli  a1, a1, 31            # a1 = start of RAM
    addi  a1, a1, 0x700         # scratch data well past the end of this program
    sd    a0, 0x100(a1)
    ld    a2, 0x100(a1)

    # sum 10 + 9 + ... + 1
    li    t0, 10
    li    t1, 0
1:  add   t1, t1, t0
    addi  t0, t0, -1
    bnez  t0, 1b

    # multiplication and division, including division by zero
    li    t2, 1234567
    mul   t3, t2, t2
    mulhu t4, t3, t3
    mulh  t5, t3, a0
    divu  t6, t3, t0            # t0 is 0 here
    remu  s0, t3, a0
    li    s1, -77
    div   s2, s1, a0
    rem   s3, s1, a0
    mulw  s4, t2, t2
    divw  s5, s1, a0

    # shifts and comparisons
    srai  s6, s1, 3
    srli  s7, s1, 60
    sllw  s8, t2, a0
    slt   s9, s1, a0
    sltu  s10, s1, a0
    xor   s11, t3, t4

    # loads and stores of every width, with and without sign extension
    li    t0, -2
    sw    t0, 0x108(a1)
    lw    t1, 0x108(a1)
    lwu   t2, 0x108(a1)
    lbu   t3, 0x109(a1)
    lb    t4, 0x109(a1)
    sh    a0, 0x10c(a1)
    lh    t5, 0x10a(a1)
    lhu   t6, 0x10c(a1)
    sb    a0, 0x110(a1)
    ld    s0, 0x108(a1)

    # a control register
    csrw  mscratch, s11
    csrr  s1, mscratch
    csrrs s2, mscratch, a0
    csrr  s3, mscratch

    # control registers as reset leaves them
    csrr  s2, mstatus
    csrr  s3, misa
    csrr  s4, medeleg
    csrr  s5, mideleg
    csrr  s6, mie
    csrr  s7, mip
    csrr  s8, mtvec
    csrr  s9, mcounteren
    csrr  s10, menvcfg
    csrr  s11, satp
    csrr  t3, mhartid
    csrr  t4, mvendorid
    csrr  t5, marchid
    csrr  t6, mimpid
    csrr  s2, pmpcfg0
    csrr  s3, pmpaddr0
    csrr  s4, mcountinhibit
    csrr  s5, sstatus
    csrr  s6, stvec
    csrr  s7, hstatus
    csrr  s8, hideleg
    csrr  s9, hedeleg
    csrr  s3, mscratch          # restore s3 for the instructions below

    # compressed instructions
    .option rvc
    c.addi s3, 1
    c.mv   s4, s3
    c.slli s4, 3
    c.li   s5, -5
    c.add  s5, s4
    .option norvc

    # jump and link
    jal   ra, 2f
    li    s6, 1                 # skipped
2:  auipc s7, 0

    # the timer: two reads, the second must not be smaller
    li    a3, 0x200c000
    ld    a4, -8(a3)
    ld    a5, -8(a3)

    # virtio network device: magic, version, device id, vendor id, features
    li    s8, 0x10008000
    lw    s9, 0(s8)
    lw    s10, 4(s8)
    lw    s11, 8(s8)
    lw    t0, 12(s8)
    sw    zero, 0x14(s8)
    lw    t1, 0x10(s8)
    li    t2, 1
    sw    t2, 0x14(s8)
    lw    t3, 0x10(s8)
    lw    t4, 0x70(s8)          # status
    lw    t5, 0x34(s8)          # largest size of queue 0

    # virtio block device
    li    s8, 0x10007000
    lw    s9, 0(s8)
    lw    s11, 8(s8)
    sw    zero, 0x14(s8)
    lw    t1, 0x10(s8)
    sw    t2, 0x14(s8)
    lw    t3, 0x10(s8)
    lw    t5, 0x34(s8)

    # virtio entropy device
    li    s8, 0x10006000
    lw    s9, 0(s8)
    lw    s11, 8(s8)
    sw    zero, 0x14(s8)
    lw    t1, 0x10(s8)
    sw    t2, 0x14(s8)
    lw    t3, 0x10(s8)
    lw    t5, 0x34(s8)

    # power off (outside the model; the comparison stops before this store)
    li    t0, 0x100000
    li    t1, 0x5555
stop:
    sw    t1, 0(t0)
3:  j     3b
