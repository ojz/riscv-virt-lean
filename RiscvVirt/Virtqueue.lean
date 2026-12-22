import RiscvVirt.Basic

/-!
# Bottom specification: the virtio split virtqueue

A virtqueue is how software lends memory to a device and gets it back.
Software (the "driver") writes a list of buffers into RAM and tells the device
where it is. The device takes buffers ("pop"), reads or fills them, and hands
them back ("complete") by writing into a second list in RAM.

Source: OASIS VIRTIO 1.2 (Committee Specification 01, 1 July 2022), section
2.7 "Split Virtqueues". Only the plain form is modelled: no indirect
descriptors, no event-index, no packed queues. The device model only defines
behaviour when those features were not negotiated.

Memory layout, all numbers little-endian:

* descriptor table at `desc`: entry `i` is 16 bytes at `desc + 16*i`:
  address (8), length (4), flags (2), next (2). Flag bit 0 = "chain continues
  at `next`", bit 1 = "device may write this buffer".
* driver area at `avail`: flags (2), idx (2), then `num` entries of 2 bytes.
* device area at `used`: flags (2), idx (2), then `num` entries of 8 bytes:
  head (4), bytes written (4).
-/

namespace RiscvVirt

/-- What the driver told the device about one queue. -/
structure QueueCfg where
  /-- Number of entries. A power of two. -/
  num : Nat := 0
  desc : Nat := 0
  avail : Nat := 0
  used : Nat := 0
  ready : Bool := false

namespace QueueCfg

def descRegion (c : QueueCfg) : Region := ⟨c.desc, 16 * c.num⟩
def availRegion (c : QueueCfg) : Region := ⟨c.avail, 6 + 2 * c.num⟩
def usedRegion (c : QueueCfg) : Region := ⟨c.used, 6 + 8 * c.num⟩

end QueueCfg

/-- One buffer of a chain. `writable` says the device may write it. -/
structure Segment where
  region : Region
  writable : Bool

/--
A chain of buffers the device has taken and not yet handed back. While a chain
is in flight, the memory it names is lent to the device.
-/
structure Chain where
  /-- Index of the first descriptor. This is the name the chain is returned under. -/
  head : Nat
  /-- All descriptor-table entries the chain uses. -/
  descs : List Nat
  segs : List Segment

namespace Chain

def readable (c : Chain) : List Region :=
  (c.segs.filter (fun s => !s.writable)).map (·.region)

def writable (c : Chain) : List Region :=
  (c.segs.filter (·.writable)).map (·.region)

/-- Total number of bytes the device may write into this chain. -/
def capacity (c : Chain) : Nat :=
  c.writable.foldl (fun n r => n + r.len) 0

/-- The bytes the driver put in the readable part, in order. -/
def input (c : Chain) (ram : Ram) : List Byte :=
  c.readable.foldr (fun r acc => ram.read r.addr r.len ++ acc) []

def descRegions (c : Chain) (cfg : QueueCfg) : List Region :=
  c.descs.map fun i => ⟨cfg.desc + 16 * i, 16⟩

end Chain

/-- The state of one queue as the device sees it. -/
structure Queue where
  cfg : QueueCfg := {}
  /-- How many chains the device has taken so far, modulo 65536. -/
  lastAvail : Nat := 0
  /-- How many chains the device has handed back so far, modulo 65536. -/
  usedIdx : Nat := 0
  inflight : List Chain := []

/--
Follow a descriptor chain starting at entry `i`. `fuel` bounds the length: a
chain longer than the queue (which includes any loop) is a driver error.
-/
def walkChain (ram : Ram) (c : QueueCfg) : (fuel : Nat) → (i : Nat) → Outcome (List Nat × List Segment)
  | 0, _ => .undefined "descriptor chain is longer than the queue, or loops"
  | fuel + 1, i => do
    Outcome.require (decide (i < c.num)) "descriptor index is outside the table"
    let d := c.desc + 16 * i
    let addr := ram.readLe d 8
    let len := ram.readLe (d + 8) 4
    let flags := ram.readLe (d + 12) 2
    let next := ram.readLe (d + 14) 2
    Outcome.require (decide (flags < 4)) "descriptor uses a flag other than NEXT and WRITE"
    Outcome.require (decide (0 < len)) "descriptor has length zero"
    Outcome.require (ram.contains addr len) "descriptor points outside RAM"
    let seg : Segment := ⟨⟨addr, len⟩, flags.testBit 1⟩
    if flags.testBit 0 then do
      let (is, ss) ← walkChain ram c fuel next
      pure (i :: is, seg :: ss)
    else
      pure ([i], [seg])

/-- In a chain, every device-readable buffer must come before every writable one. -/
def readableFirst : List Segment → Bool
  | [] => true
  | s :: rest => if s.writable then rest.all (·.writable) else readableFirst rest

namespace Queue

/--
The device takes the next chain the driver made available. Disabled when there
is none. The device reads the driver area and the descriptor table at this
moment, in one step.
-/
def pop (ram : Ram) (q : Queue) : Outcome Queue := do
  Outcome.enabled q.cfg.ready
  let availIdx := ram.readLe (q.cfg.avail + 2) 2
  let pending := (availIdx + 65536 - q.lastAvail) % 65536
  Outcome.enabled (pending != 0)
  Outcome.require (decide (pending ≤ q.cfg.num)) "driver made more chains available than the queue holds"
  let head := ram.readLe (q.cfg.avail + 4 + 2 * (q.lastAvail % q.cfg.num)) 2
  let (descs, segs) ← walkChain ram q.cfg q.cfg.num head
  Outcome.require (readableFirst segs) "a device-writable buffer comes before a device-readable one"
  Outcome.require (descs.all fun i => q.inflight.all fun c => !c.descs.contains i)
    "driver reused a descriptor that is still in flight"
  pure { q with
    lastAvail := (q.lastAvail + 1) % 65536
    inflight := ⟨head, descs, segs⟩ :: q.inflight }

/-- Write `bytes` into the given buffers, filling them in order. -/
def fill (ram : Ram) : List Region → List Byte → Ram
  | [], _ => ram
  | r :: rs, bytes => fill (ram.write r.addr (bytes.take r.len)) rs (bytes.drop r.len)

/--
The device hands back the chain `c`, having written `out` into its writable
part. Chains may come back in any order. The buffer contents are written
first, then the entry in the device area, then the new index. That `c` is in
flight is checked by the callers, not here. No interrupt is raised here.
-/
def complete (ram : Ram) (q : Queue) (c : Chain) (out : List Byte) : Queue × Ram :=
  let ram := fill ram c.writable out
  let slot := q.cfg.used + 4 + 8 * (q.usedIdx % q.cfg.num)
  let ram := ram.writeLe slot 4 c.head
  let ram := ram.writeLe (slot + 4) 4 out.length
  let usedIdx := (q.usedIdx + 1) % 65536
  let ram := ram.writeLe (q.cfg.used + 2) 2 usedIdx
  ({ q with usedIdx := usedIdx, inflight := q.inflight.filter (fun x => x.head != c.head) }, ram)

/-- Output buffers currently lent to the device. Their content is not settled until they come back. -/
def lentOutput (q : Queue) : List Region :=
  q.inflight.foldr (fun c acc => c.writable ++ acc) []

/--
Memory the device may write at any moment: the device area of a ready queue,
and every lent output buffer. Lent output buffers count whether or not the
queue is ready, so that this list always covers what `World.busRead` refuses
to read.
-/
def deviceWrites (q : Queue) : List Region :=
  (if q.cfg.ready then [q.cfg.usedRegion] else []) ++ q.lentOutput

/-- Memory the device reads and the driver must leave alone: lent input buffers and their descriptors. -/
def deviceReads (q : Queue) : List Region :=
  q.inflight.foldr (fun c acc => c.readable ++ c.descRegions q.cfg ++ acc) []

/-- The tables the driver owns but the device also reads. -/
def driverTables (q : Queue) : List Region :=
  if q.cfg.ready then [q.cfg.descRegion, q.cfg.availRegion] else []

end Queue

end RiscvVirt
