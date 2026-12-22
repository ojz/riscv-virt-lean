import RiscvVirt.Virtqueue

/-!
# Bottom specification: a virtio device behind the MMIO transport

Each device is a small window of 32-bit registers in physical memory, plus the
virtqueues it serves. This file says what a register read returns, what a
register write does, and what a device may do on its own.

Sources: OASIS VIRTIO 1.2 (CS01), sections 2.1 to 2.4 (status, features,
notifications), 3.1 (initialisation), 4.2.2 (MMIO register layout, version 2),
5.1 (network), 5.2 (block), 5.4 (entropy).

## How this specification is kept sound

The model is deliberately narrow and deliberately permissive.

* Narrow: it only defines behaviour for a driver that follows the standard's
  rules and negotiates exactly the features in `Kind.wanted`, or for the
  block device those and "flush" (`Kind.accepts`). Anything else is
  `undefined`.
* Permissive: where a real device has freedom (when to take a buffer, in what
  order to return buffers, whether to raise an interrupt), the model allows
  every choice. The choice is the `Action` argument of `Device.act`.

A theorem proved against this model therefore holds for every device that does
no more than the model allows, given that our software never reaches
`undefined`.

What is described is the emulator, QEMU 11.1.0 in the one configuration of
`RiscvVirt/Qemu.lean`; the standard is a source, not the thing described.
Where the two were found to differ, the description follows what was measured
from QEMU or says `undefined`. It never follows the standard against a
measurement.
-/

namespace RiscvVirt

def Outcome.orUndefined (o : Option α) (why : String) : Outcome α :=
  match o with
  | some a => .ok a
  | none => .undefined why

def Outcome.orDisabled (o : Option α) : Outcome α :=
  match o with
  | some a => .ok a
  | none => .disabled

/-- The three kinds of device on the machine. -/
inductive Kind where
  | net
  | blk
  | entropy
  deriving DecidableEq

def featVersion1 : Nat := 2 ^ 32
def featNetMac : Nat := 2 ^ 5
/-- Block device: the driver may send flush requests (feature bit 9 of the standard). -/
def featBlkFlush : Nat := 2 ^ 9

namespace Kind

/-- The device identifier the standard assigns. -/
def deviceId : Kind → Nat
  | net => 1
  | blk => 2
  | entropy => 4

/-- Network has a receive queue (0) and a transmit queue (1). The others have one queue. -/
def numQueues : Kind → Nat
  | net => 2
  | blk => 1
  | entropy => 1

/--
The one set of features under which this model defines behaviour: the modern
(version 1) interface, and for the network device also "the device has a MAC
address". The driver must negotiate exactly this set.
-/
def wanted : Kind → Nat
  | net => featVersion1 + featNetMac
  | blk => featVersion1
  | entropy => featVersion1

/--
The feature sets a driver may negotiate with a device that offers `offered`:
the set `wanted`, and for the block device also `wanted` with "flush", when
the device offers it. Under any other set the model defines no behaviour.
-/
def accepts (k : Kind) (offered features : Nat) : Bool :=
  features == k.wanted ||
    (k == blk && features == featVersion1 + featBlkFlush && offered &&& featBlkFlush == featBlkFlush)

end Kind

/-- Facts about one concrete device as the virtual machine is configured. They never change. -/
structure Params where
  kind : Kind
  vendorId : Nat
  /-- Feature bits the device offers, as a 64-bit number. -/
  offered : Nat
  /-- Largest queue size the device accepts. -/
  queueNumMax : Nat
  /--
  The device-specific configuration bytes the driver may read. Network: the six
  bytes of the MAC address. Block: the capacity in 512-byte sectors, 8 bytes.
  Entropy: nothing.
  -/
  config : List Byte

/-- The model is only meaningful for a device that offers the features we rely on. -/
def Params.wellFormed (p : Params) : Bool :=
  p.offered &&& p.kind.wanted == p.kind.wanted

/-- The state of one device. -/
structure Device where
  params : Params
  /-- The status register: 0 after reset, then 1, 3, 11, 15 as set-up proceeds. -/
  status : Nat := 0
  deviceFeaturesSel : Nat := 0
  driverFeaturesSel : Nat := 0
  driverFeatures : Nat := 0
  queueSel : Nat := 0
  queues : List Queue
  /--
  The interrupt status bits. In the standard bit 0 means a buffer was returned
  and bit 1 that the configuration changed. In this model only the free action
  `interrupt` sets them, at any moment the device is running, also spuriously
  or never: returning a buffer does not set bit 0 by itself.
  -/
  interruptStatus : Nat := 0
  /-- Block device only: the content of the disk, by byte offset. -/
  disk : Nat → Byte := fun _ => 0
  /--
  Block device only: the content the disk had at power-on or, later, when the
  last flush request succeeded. Nothing in this model reads it: the model has
  no loss of power, and this field is a record, not a guarantee. It is too
  generous in two cases: a write answered while a flush request is still
  outstanding is counted, and a successful flush after a failed one counts
  everything written before. With "flush" negotiated, QEMU 11.1.0 passes a
  flush request to the host as a request to make everything written so far
  permanent, and reports the host's failure as a failed request (measured
  2026-12-22 with an injected error). What is permanent without a flush is
  not measured and not claimed.
  -/
  flushed : Nat → Byte := fun _ => 0
  /--
  Per queue: the index of the driver's ring (the 16-bit number the driver
  keeps two bytes into its ring) as it stood when the driver last notified
  the device of that queue; 0 before the first notification. Nothing in this
  model reads it, and the device stays free to take a chain it was never
  told of. It is kept so that a statement can say which chains the device
  has been told of. QEMU 11.1.0 did not send a frame offered on the transmit
  queue until it was notified (measured 2026-12-22).
  -/
  noticed : List Nat := []

namespace Device

/--
A device as it is after power-on. The disk content is given; what a flush has
secured is that same content; no queue has been notified.
-/
def fresh (params : Params) (disk : Nat → Byte) : Device :=
  { params := params
    queues := List.replicate params.kind.numQueues {}
    disk := disk
    flushed := disk
    noticed := List.replicate params.kind.numQueues 0 }

/-- The interrupt line of the device is raised exactly while this is true. -/
def interruptLine (d : Device) : Bool :=
  d.interruptStatus != 0

/-! ## Register reads -/

def readReg (d : Device) (off : Nat) : Outcome Nat :=
  if off == 0x000 then pure 0x74726976            -- magic value "virt"
  else if off == 0x004 then pure 2                -- transport version
  else if off == 0x008 then pure d.params.kind.deviceId
  else if off == 0x00c then pure d.params.vendorId
  else if off == 0x010 then do                    -- device features, 32 bits at a time
    -- The standard says a selector above 1 reads as zero only for the PCI
    -- transport; for MMIO it gives the bit ranges and nothing more. QEMU 11.1.0 was
    -- measured (2026-12-05) to answer selector 2 with the upper word, the same
    -- as for selector 1. The model makes no promise for a selector above 1.
    Outcome.require (decide (d.deviceFeaturesSel ≤ 1)) "device features read with a selector above 1"
    pure (if d.deviceFeaturesSel == 0 then d.params.offered % 2 ^ 32
          else d.params.offered / 2 ^ 32 % 2 ^ 32)
  else if off == 0x034 then do                    -- largest size of the selected queue
    -- A real device may have queues this model leaves out (QEMU's network
    -- device has a third, control queue). Asking about them is not covered.
    Outcome.require (decide (d.queueSel < d.queues.length)) "queue size read for a queue the model does not cover"
    pure d.params.queueNumMax
  else if off == 0x044 then do                    -- is the selected queue ready
    let q ← Outcome.orUndefined d.queues[d.queueSel]? "queue ready read for a queue the model does not cover"
    pure (if q.cfg.ready then 1 else 0)
  else if off == 0x060 then pure d.interruptStatus
  else if off == 0x070 then pure d.status
  -- The configuration generation. The model assumes the configuration never
  -- changes. On QEMU 11.1.0 it does change, and this counter with it, when
  -- the operator changes the link state or the disk size from the monitor
  -- (measured 2026-12-08). That is an assumption about the outside: the model
  -- does not cover a run in which the operator does so.
  else if off == 0x0fc then pure 0
  else .undefined "read of a register that is write-only, reserved, or not modelled"

/-- Software reads `len` bytes at offset `off` of the device window. -/
def read (d : Device) (off len : Nat) : Outcome (List Byte) :=
  if off < 0x100 then do
    Outcome.require (len == 4 && off % 4 == 0) "register read is not 32 bits wide and aligned"
    let v ← d.readReg off
    pure (natToLe v 4)
  else do
    let o := off - 0x100
    Outcome.require (d.status == 11 || d.status == 15) "configuration read before features were agreed"
    Outcome.require ((len == 1 || len == 2 || len == 4) && o % len == 0) "configuration read of a bad width or alignment"
    Outcome.require (decide (o + len ≤ d.params.config.length)) "configuration read outside the modelled fields"
    pure ((d.params.config.drop o).take len)

/-! ## Register writes -/

def isPowerOfTwo (n : Nat) : Bool :=
  n != 0 && n &&& (n - 1) == 0

/-- Change the set-up of the selected queue. Only allowed in the set-up phase, before the queue is ready. -/
def setQueue (d : Device) (f : QueueCfg → QueueCfg) : Outcome Device := do
  Outcome.require (d.status == 11) "queue set-up outside the set-up phase"
  let q ← Outcome.orUndefined d.queues[d.queueSel]? "queue set-up for a queue that does not exist"
  Outcome.require (!q.cfg.ready) "queue set-up changed after the queue was made ready"
  pure { d with queues := d.queues.set d.queueSel { q with cfg := f q.cfg } }

def setLow (old v : Nat) : Nat := old / 2 ^ 32 * 2 ^ 32 + v
def setHigh (old v : Nat) : Nat := v * 2 ^ 32 + old % 2 ^ 32

/-- The driver declares the selected queue ready. Its three tables must be sane. -/
def makeReady (ram : Ram) (d : Device) : Outcome Device := do
  Outcome.require (d.status == 11) "queue made ready outside the set-up phase"
  let q ← Outcome.orUndefined d.queues[d.queueSel]? "queue made ready that does not exist"
  let c := q.cfg
  Outcome.require (!c.ready) "queue made ready twice"
  Outcome.require (c.num != 0) "queue made ready without a size"
  Outcome.require (c.desc % 16 == 0 && c.avail % 2 == 0 && c.used % 4 == 0) "queue table is misaligned"
  Outcome.require (ram.contains c.desc c.descRegion.len && ram.contains c.avail c.availRegion.len
      && ram.contains c.used c.usedRegion.len) "queue table is not inside RAM"
  Outcome.require (pairwiseDisjoint [c.descRegion, c.availRegion, c.usedRegion]) "queue tables overlap"
  pure { d with queues := d.queues.set d.queueSel { q with cfg := { c with ready := true } } }

/--
The driver writes the status register. The model follows the set-up order of
the standard exactly: reset (0), then 1, then 3, then 11, then 15.
-/
def writeStatus (d : Device) (v : Nat) : Outcome Device :=
  if v == 0 then do
    -- A reset forgets every chain the device holds: the memory they name is
    -- the driver's again, and the device writes nothing afterwards (virtio
    -- 1.3, section 2.4, says so; measured on QEMU 11.1.0 on 2026-12-05 for the
    -- network and block devices). QEMU's block device carries out the
    -- requests it holds during the reset write; here that is the device
    -- serving them just before it, which it may always do, and software
    -- cannot tell the two apart. Whether a held request was served is the
    -- device's choice. The entropy device was measured on 2026-12-08 (QEMU
    -- 11.1.0, with a rate limit so that it held buffers at the reset): it
    -- forgets them and writes to none of them afterwards.
    -- The disk content and what a flush has secured survive a reset.
    pure { fresh d.params d.disk with flushed := d.flushed }
  else if d.status == 0 && v == 1 then pure { d with status := 1 }
  else if d.status == 1 && v == 3 then pure { d with status := 3 }
  else if d.status == 3 && v == 11 then do
    Outcome.require (d.params.kind.accepts d.params.offered d.driverFeatures) "driver negotiated a feature set the model does not cover"
    pure { d with status := 11 }
  else if d.status == 11 && v == 15 then pure { d with status := 15 }
  else .undefined "status written out of the standard set-up order"

def writeReg (ram : Ram) (d : Device) (off v : Nat) : Outcome Device :=
  if off == 0x014 then pure { d with deviceFeaturesSel := v }
  else if off == 0x024 then do
    Outcome.require (d.status == 3) "feature negotiation outside its phase"
    pure { d with driverFeaturesSel := v }
  else if off == 0x020 then do
    Outcome.require (d.status == 3) "feature negotiation outside its phase"
    if d.driverFeaturesSel == 0 then pure { d with driverFeatures := setLow d.driverFeatures v }
    else if d.driverFeaturesSel == 1 then pure { d with driverFeatures := setHigh d.driverFeatures v }
    else .undefined "driver feature word other than 0 or 1"
  else if off == 0x030 then pure { d with queueSel := v }
  else if off == 0x038 then do
    Outcome.require (isPowerOfTwo v && decide (v ≤ d.params.queueNumMax)) "queue size is not a power of two within the limit"
    d.setQueue fun c => { c with num := v }
  else if off == 0x044 then
    if v == 1 then d.makeReady ram
    else .undefined "queue disabled or ready written with a value other than 1"
  else if off == 0x050 then do
    Outcome.require (d.status == 15) "notification before the device is live"
    let q ← Outcome.orUndefined d.queues[v]? "notification for a queue that does not exist"
    Outcome.require q.cfg.ready "notification for a queue that is not ready"
    pure { d with noticed := d.noticed.set v (ram.readLe (q.cfg.avail + 2) 2) }
  else if off == 0x064 then pure { d with interruptStatus := d.interruptStatus &&& (2 ^ 32 - 1 - v) }
  else if off == 0x070 then d.writeStatus v
  else if off == 0x080 then d.setQueue fun c => { c with desc := setLow c.desc v }
  else if off == 0x084 then d.setQueue fun c => { c with desc := setHigh c.desc v }
  else if off == 0x090 then d.setQueue fun c => { c with avail := setLow c.avail v }
  else if off == 0x094 then d.setQueue fun c => { c with avail := setHigh c.avail v }
  else if off == 0x0a0 then d.setQueue fun c => { c with used := setLow c.used v }
  else if off == 0x0a4 then d.setQueue fun c => { c with used := setHigh c.used v }
  else .undefined "write of a register that is read-only, reserved, or not modelled"

/-- Software writes `bytes` at offset `off` of the device window. -/
def write (ram : Ram) (d : Device) (off : Nat) (bytes : List Byte) : Outcome Device := do
  Outcome.require (decide (off < 0x100)) "write to the device configuration"
  Outcome.require (bytes.length == 4 && off % 4 == 0) "register write is not 32 bits wide and aligned"
  d.writeReg ram off (leToNat bytes)

end Device

/-! ## What a device may do on its own -/

/-- What the outside world can observe a device do, or does to it. -/
inductive Event where
  /-- A frame arrived from the network. Its content is chosen by the outside world. -/
  | netRx (frame : List Byte)
  /-- The machine sent a frame to the network. -/
  | netTx (frame : List Byte)
  /-- The entropy device delivered these bytes. -/
  | entropy (bytes : List Byte)
  /--
  The wall clock now shows `t`: nanoseconds since the start of 1970. This is
  not something a device does. It is listed here because, like an arriving
  frame, it is something the outside world does to the machine, and statements
  about dates need to see it.
  -/
  | clock (t : Nat)
  /--
  Time passed, and the timer now shows `t` (the whole number the machine
  keeps, of which software reads the low 64 bits). Like the wall clock, not
  something a device does; listed so that statements about durations can see
  that time went by between two other events.
  -/
  | time (t : Nat)

/--
One step a live device may take by itself. Every argument that is not
determined by the device state is a free choice of the device or of the
outside world.
-/
inductive Action where
  /-- Take the next available chain of the given queue. -/
  | pop (queue : Nat)
  /--
  Write the flags word at the start of the device area: its two bytes become
  the low sixteen bits of `flags`, any value. The standard gives this word to
  the device. QEMU 11.1.0 keeps there the "no notification needed" hint in
  bit 0 and changes that bit only (measured 2026-12-08); other devices may
  write the whole word.
  -/
  | usedFlags (queue : Nat) (flags : Nat)
  /--
  Write arbitrary bytes into the slot of the device area that the next returned
  chain will use. A real device fills that slot before it publishes it, so
  software that looks at it early may see a half-written entry.

  This is allowed whether or not a chain is in flight. When as many returned
  entries are unread as the queue has slots, that slot is the oldest unread
  entry, and this action destroys it. No conforming device does that; the model
  is freer than any device here. A driver that is to be proved against it must
  therefore keep at most `num - 1` chains offered or returned and unread.
  -/
  | scribble (queue : Nat) (bytes : List Byte)
  /-- Raise interrupt bits (1, 2 or both). May happen at any time while the device is running (status 15), also spuriously. -/
  | interrupt (bits : Nat)
  /-- Deliver a received frame into a receive buffer. The 12 header bytes are not specified. -/
  | netReceive (head : Nat) (header : List Byte) (frame : List Byte)
  /-- Send the frame in a transmit buffer. -/
  | netTransmit (head : Nat)
  /--
  Serve a block request. `fault = none`: the request succeeds. `fault = some
  junk`: the storage failed; the affected bytes become `junk` and the request
  reports an error. A flush request affects no bytes: its `junk` is empty.
  -/
  | blkServe (head : Nat) (fault : Option (List Byte))
  /-- Fill an entropy buffer with at least one byte. -/
  | entropyFill (head : Nat) (bytes : List Byte)
  /--
  Network and block devices only: write any bytes into the device-writable
  part of a chain the device holds, and keep holding it. Measured on QEMU
  11.1.0 (2026-12-05): a frame that does not fit the buffer at the head of
  the receive queue is partly copied into that buffer and then dropped, and
  the buffer is not handed back. So the content of a lent buffer may change
  at any time, not only when it comes back.
  -/
  | hold (queue head : Nat) (bytes : List Byte)
  /--
  Block device only: carry out the disk part of a write request the device
  holds, without handing the request back. `fault` as for `blkServe`. With
  this, a write request that never came back (because the device was reset
  first) may or may not have reached the disk.
  -/
  | blkCommit (head : Nat) (fault : Option (List Byte))

namespace Device

/-- Find an in-flight chain by queue number and head. -/
def chain (d : Device) (queue head : Nat) : Outcome (Queue × Chain) := do
  let q ← Outcome.orDisabled d.queues[queue]?
  let c ← Outcome.orDisabled (q.inflight.find? fun c => c.head == head)
  pure (q, c)

def finish (d : Device) (ram : Ram) (queue : Nat) (q : Queue) (c : Chain) (out : List Byte)
    (events : List Event) : Outcome (Device × Ram × List Event) :=
  let (q, ram) := q.complete ram c out
  pure ({ d with queues := d.queues.set queue q }, ram, events)

/--
Largest Ethernet frame the machine may send, without the checksum trailer; also
the frame length a receive buffer must have room for. Received frames may be
longer (QEMU 11.1.0 was measured to deliver them): any frame that fits the
buffer it is delivered into.
-/
def maxFrame : Nat := 1514

/-- Length of the virtio network header in front of every frame. -/
def netHeader : Nat := 12

def netReceive (d : Device) (ram : Ram) (head : Nat) (header frame : List Byte) :
    Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind == .net)
  let (q, c) ← d.chain 0 head
  -- The two duties come before the question whether this frame fits, so that
  -- a receive chain the device cannot use is outside the specification
  -- whatever frame arrives (QEMU 11.1.0 stops the device on such a chain).
  Outcome.require c.readable.isEmpty "receive buffer has a device-readable part"
  Outcome.require (decide (netHeader + maxFrame ≤ c.capacity)) "receive buffer is smaller than 1526 bytes"
  Outcome.enabled (header.length == netHeader && decide (netHeader + frame.length ≤ c.capacity))
  d.finish ram 0 q c (header ++ frame) [.netRx frame]

def netTransmit (d : Device) (ram : Ram) (head : Nat) : Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind == .net)
  let (q, c) ← d.chain 1 head
  let bytes := c.input ram
  Outcome.require c.writable.isEmpty "transmit buffer has a device-writable part"
  Outcome.require (decide (netHeader + 14 ≤ bytes.length ∧ bytes.length ≤ netHeader + maxFrame))
    "transmitted frame is shorter than an Ethernet header or longer than 1514 bytes"
  Outcome.require (bytes.getD 0 0 == 0 && bytes.getD 1 0 == 0 && bytes.getD 10 0 == 0 && bytes.getD 11 0 == 0)
    "transmit header asks for an offload that was not negotiated"
  d.finish ram 1 q c [] [.netTx (bytes.drop netHeader)]

/-- Replace `bytes.length` bytes of the disk starting at byte offset `at`. -/
def diskWrite (disk : Nat → Byte) (start : Nat) (bytes : List Byte) : Nat → Byte :=
  fun a => if start ≤ a ∧ a < start + bytes.length then bytes.getD (a - start) 0 else disk a

/--
The bytes of the disk a block request names, and whether it writes them;
`none` if the request is neither a read nor a write (a flush names no
bytes). For a read the length is
the room the chain offers, less the status byte; for a write, the data after
the 16-byte header.
-/
def blkRange (ram : Ram) (c : Chain) : Option (Region × Bool) :=
  let req := c.input ram
  let type := leToNat (req.take 4)
  let start := 512 * leToNat ((req.drop 8).take 8)
  if type == 0 then some (⟨start, c.capacity - 1⟩, false)
  else if type == 1 then some (⟨start, req.length - 16⟩, true)
  else none

/-- Two block requests name a common byte of the disk, and at least one of them writes. -/
def blkClash (ram : Ram) (a b : Chain) : Bool :=
  match blkRange ram a, blkRange ram b with
  | some (ra, wa), some (rb, wb) => (wa || wb) && ra.overlaps rb
  | _, _ => false

def blkServe (d : Device) (ram : Ram) (head : Nat) (fault : Option (List Byte)) :
    Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind == .blk)
  let (q, c) ← d.chain 0 head
  let req := c.input ram
  let cap := c.capacity
  Outcome.require (decide (16 ≤ req.length)) "block request header is incomplete"
  Outcome.require (decide (1 ≤ cap)) "block request has no room for the status byte"
  -- QEMU 11.1.0 works on the requests it holds together and in no fixed
  -- order (measured 2026-12-05: a read offered after a write to the same
  -- sector came back first, with the new data). This model carries out a
  -- request in one step when it hands it back, which is the same thing as
  -- long as no two requests in flight touch a common sector with one of them
  -- writing. Software must not let that happen.
  Outcome.require (q.inflight.all fun o => o.head == head || !blkClash ram c o)
    "block request served while an overlapping request is in flight, one of them a write"
  let type := leToNat (req.take 4)
  let start := 512 * leToNat ((req.drop 8).take 8)
  let data := req.drop 16
  let diskBytes := 512 * leToNat (d.params.config.take 8)
  if type == 0 then do                              -- read sectors
    let n := cap - 1
    Outcome.require data.isEmpty "block read carries data"
    Outcome.require (n != 0 && n % 512 == 0 && decide (start + n ≤ diskBytes))
      "block read is not a whole number of sectors inside the disk"
    match fault with
    | none => d.finish ram 0 q c ((List.range n).map (fun i => d.disk (start + i)) ++ [0]) []
    | some junk => do
      Outcome.enabled (junk.length == n)
      d.finish ram 0 q c (junk ++ [1]) []
  else if type == 1 then do                         -- write sectors
    let n := data.length
    Outcome.require (cap == 1) "block write has a device-writable part beyond the status byte"
    Outcome.require (n != 0 && n % 512 == 0 && decide (start + n ≤ diskBytes))
      "block write is not a whole number of sectors inside the disk"
    match fault with
    | none =>
      let d' : Device := { d with disk := diskWrite d.disk start data }
      d'.finish ram 0 q c [0] []
    | some junk => do
      Outcome.enabled (junk.length == n)
      let d' : Device := { d with disk := diskWrite d.disk start junk }
      d'.finish ram 0 q c [1] []
  else if type == 4 then do                         -- flush
    -- The standard (virtio 1.2, section 5.2.6) has the driver send a flush
    -- only when the feature was negotiated, with sector 0 and without data.
    Outcome.require (d.driverFeatures &&& featBlkFlush == featBlkFlush) "flush request without the flush feature"
    Outcome.require (start == 0 && data.isEmpty) "flush request names a sector or carries data"
    Outcome.require (cap == 1) "flush request has a device-writable part beyond the status byte"
    match fault with
    | none =>
      let d' : Device := { d with flushed := d.disk }
      d'.finish ram 0 q c [0] []
    | some junk => do
      Outcome.enabled junk.isEmpty
      d.finish ram 0 q c [1] []
  else .undefined "block request type other than read, write or flush"

def entropyFill (d : Device) (ram : Ram) (head : Nat) (bytes : List Byte) :
    Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind == .entropy)
  let (q, c) ← d.chain 0 head
  Outcome.require c.readable.isEmpty "entropy buffer has a device-readable part"
  Outcome.enabled (decide (1 ≤ bytes.length ∧ bytes.length ≤ c.capacity))
  d.finish ram 0 q c bytes [.entropy bytes]

def hold (d : Device) (ram : Ram) (queue head : Nat) (bytes : List Byte) :
    Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind != .entropy)
  let (_, c) ← d.chain queue head
  Outcome.enabled (decide (bytes.length ≤ c.capacity))
  pure (d, Queue.fill ram c.writable bytes, [])

def blkCommit (d : Device) (ram : Ram) (head : Nat) (fault : Option (List Byte)) :
    Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.params.kind == .blk)
  let (_, c) ← d.chain 0 head
  let req := c.input ram
  Outcome.enabled (decide (16 ≤ req.length) && leToNat (req.take 4) == 1)
  let start := 512 * leToNat ((req.drop 8).take 8)
  let data := req.drop 16
  let diskBytes := 512 * leToNat (d.params.config.take 8)
  Outcome.require (data.length != 0 && data.length % 512 == 0 && decide (start + data.length ≤ diskBytes))
    "block write is not a whole number of sectors inside the disk"
  match fault with
  | none => pure ({ d with disk := diskWrite d.disk start data }, ram, [])
  | some junk => do
    Outcome.enabled (junk.length == data.length)
    pure ({ d with disk := diskWrite d.disk start junk }, ram, [])

/-- A live device takes one step of its own. A device that is not live does nothing. -/
def act (d : Device) (ram : Ram) (a : Action) : Outcome (Device × Ram × List Event) := do
  Outcome.enabled (d.status == 15)
  match a with
  | .pop queue => do
    let q ← Outcome.orDisabled d.queues[queue]?
    let q ← q.pop ram
    pure ({ d with queues := d.queues.set queue q }, ram, [])
  | .usedFlags queue flags => do
    let q ← Outcome.orDisabled d.queues[queue]?
    Outcome.enabled q.cfg.ready
    pure (d, ram.writeLe q.cfg.used 2 flags, [])
  | .scribble queue bytes => do
    let q ← Outcome.orDisabled d.queues[queue]?
    Outcome.enabled (q.cfg.ready && bytes.length == 8)
    pure (d, ram.write (q.cfg.used + 4 + 8 * (q.usedIdx % q.cfg.num)) bytes, [])
  | .interrupt bits => do
    Outcome.enabled (bits == 1 || bits == 2 || bits == 3)
    pure ({ d with interruptStatus := d.interruptStatus ||| bits }, ram, [])
  | .netReceive head header frame => d.netReceive ram head header frame
  | .netTransmit head => d.netTransmit ram head
  | .blkServe head fault => d.blkServe ram head fault
  | .entropyFill head bytes => d.entropyFill ram head bytes
  | .hold queue head bytes => d.hold ram queue head bytes
  | .blkCommit head fault => d.blkCommit ram head fault

end Device

end RiscvVirt
