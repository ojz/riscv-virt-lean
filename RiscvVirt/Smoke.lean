import RiscvVirt.World

/-!
# Sanity checks for the bottom specification

These are not proofs about our software. They run the specification on small
hand-made scenarios and check that it answers as intended. Each `#guard` line
is evaluated when this file is compiled; if one is false the build fails.

They guard against slips in the specification itself (a wrong offset, a
reversed condition). They do not show that the specification matches QEMU.
-/

namespace RiscvVirt.Smoke

def isOk : Outcome α → Bool
  | .ok _ => true
  | _ => false

def isUndefined : Outcome α → Bool
  | .undefined _ => true
  | _ => false

def isDisabled : Outcome α → Bool
  | .disabled => true
  | _ => false

def base : Nat := qemuVirtRamBase

def params : Slot → Params
  | .net => { kind := .net, vendorId := 0x554d4551, offered := featVersion1 + featNetMac + 2 ^ 28,
              queueNumMax := 256, config := [0x52, 0x54, 0x00, 0x12, 0x34, 0x56] }
  | .blk => { kind := .blk, vendorId := 0x554d4551, offered := featVersion1 + 2 ^ 28,
              queueNumMax := 256, config := natToLe 8 8 }
  | .rng => { kind := .entropy, vendorId := 0x554d4551, offered := featVersion1 + 2 ^ 28,
              queueNumMax := 8, config := [] }

/-- 128 KiB of zeroed RAM, an 8-sector disk of zeroes. -/
def world0 : World :=
  World.boot { base := base, size := 0x20000, byte := fun _ => 0 } params (fun _ => 0)

def reg (w : World) (s : Slot) (off v : Nat) : Outcome World :=
  w.busWrite qemuVirt (qemuVirt.slotBase s + off) (natToLe v 4)

def regIs (w : World) (s : Slot) (off v : Nat) : Bool :=
  match w.busRead qemuVirt (qemuVirt.slotBase s + off) 4 with
  | .ok bytes => leToNat bytes == v
  | _ => false

def mem (w : World) (addr : Nat) (bytes : List Byte) : Outcome World :=
  w.busWrite qemuVirt addr bytes

def memIs (w : World) (addr : Nat) (bytes : List Byte) : Bool :=
  match w.busRead qemuVirt addr bytes.length with
  | .ok got => got == bytes
  | _ => false

def step (w : World) (s : Slot) (a : Action) : Outcome World := do
  let (w, _) ← w.act s a
  pure w

/-- Queue `q` keeps its tables at these addresses, four entries each. -/
def descAt (q : Nat) : Nat := base + 0x1000 + 0x3000 * q
def availAt (q : Nat) : Nat := base + 0x2000 + 0x3000 * q
def usedAt (q : Nat) : Nat := base + 0x3000 + 0x3000 * q

def setUpQueue (w : World) (s : Slot) (q : Nat) : Outcome World := do
  let w ← reg w s 0x030 q
  let w ← reg w s 0x038 4
  let w ← reg w s 0x080 (descAt q)
  let w ← reg w s 0x084 0
  let w ← reg w s 0x090 (availAt q)
  let w ← reg w s 0x094 0
  let w ← reg w s 0x0a0 (usedAt q)
  let w ← reg w s 0x0a4 0
  reg w s 0x044 1

/-- The standard set-up sequence, negotiating `features`, with `queues` queues. -/
def bringUp (w : World) (s : Slot) (features queues : Nat) : Outcome World := do
  let w ← reg w s 0x070 0
  let w ← reg w s 0x070 1
  let w ← reg w s 0x070 3
  let w ← reg w s 0x024 0
  let w ← reg w s 0x020 (features % 2 ^ 32)
  let w ← reg w s 0x024 1
  let w ← reg w s 0x020 (features / 2 ^ 32)
  let w ← reg w s 0x070 11
  let w ← (List.range queues).foldlM (fun w q => setUpQueue w s q) w
  reg w s 0x070 15

/-- Write descriptor `i` of queue `q`. -/
def desc (w : World) (q i addr len flags next : Nat) : Outcome World :=
  mem w (descAt q + 16 * i) (natToLe addr 8 ++ natToLe len 4 ++ natToLe flags 2 ++ natToLe next 2)

/-- Make the chain starting at descriptor `head` the `n`-th available chain of queue `q`. -/
def offer (w : World) (q n head : Nat) : Outcome World := do
  let w ← mem w (availAt q + 4 + 2 * (n % 4)) (natToLe head 2)
  mem w (availAt q + 2) (natToLe (n + 1) 2)

/-! ## Identification and set-up -/

#guard regIs world0 .net 0x000 0x74726976
#guard regIs world0 .net 0x004 2
#guard regIs world0 .net 0x008 1
#guard regIs world0 .blk 0x008 2
#guard regIs world0 .rng 0x008 4
#guard isOk (bringUp world0 .rng featVersion1 1)
#guard isOk (bringUp world0 .net (featVersion1 + featNetMac) 2)
-- Negotiating a feature the model does not cover is outside the specification.
#guard isUndefined (bringUp world0 .rng (featVersion1 + 2 ^ 28) 1)
-- So is skipping a step of the set-up order.
#guard isUndefined (reg world0 .rng 0x070 3)
-- So is touching an address that is neither RAM nor a device window.
#guard isUndefined (world0.busRead qemuVirt 0x10000000 1)
-- QEMU's network device has a third queue the model leaves out; asking about it is not covered.
#guard isUndefined (do let w ← reg world0 .net 0x030 2; w.busRead qemuVirt (qemuVirt.slotBase .net + 0x034) 4)
#guard regIs world0 .net 0x034 256
-- The timer can be read as one 8-byte value, and only moves forward.
#guard match (world0.tick 5).busRead qemuVirt 0x200bff8 8 with
  | .ok bytes => leToNat bytes == 5
  | _ => false
#guard isUndefined (world0.busRead qemuVirt 0x200bff8 4)
-- Device features are only promised for selectors 0 and 1.
#guard isUndefined (do let w ← reg world0 .net 0x014 2; w.busRead qemuVirt (qemuVirt.slotBase .net + 0x010) 4)
-- A device that is not live does nothing.
#guard isDisabled (world0.act .rng (.pop 0))

/-! ## Entropy -/

def rngBuf : Nat := base + 0x10000

def rngLent : Outcome World := do
  let w ← bringUp world0 .rng featVersion1 1
  let w ← desc w 0 0 rngBuf 16 2 0
  let w ← offer w 0 0 0
  let w ← reg w .rng 0x050 0
  step w .rng (.pop 0)

def rngDone : Outcome World := do
  let w ← rngLent
  step w .rng (.entropyFill 0 [0xaa, 0xbb, 0xcc])

#guard isOk rngDone
-- While the buffer is lent, software may neither read nor write it.
#guard isUndefined (do let w ← rngLent; w.busRead qemuVirt rngBuf 1)
#guard isUndefined (do let w ← rngLent; mem w (rngBuf + 15) [0])
-- Software may never write the device's own table.
#guard isUndefined (do let w ← rngLent; mem w (usedAt 0 + 2) [0])
-- After the device hands the buffer back: three bytes, recorded as chain 0 with length 3.
#guard match rngDone with
  | .ok w => memIs w rngBuf [0xaa, 0xbb, 0xcc, 0] && memIs w (usedAt 0 + 2) (natToLe 1 2)
      && memIs w (usedAt 0 + 4) (natToLe 0 4 ++ natToLe 3 4)
  | _ => false
-- The slot the device will publish next may hold anything before it is published.
#guard match (do let w ← rngLent; step w .rng (.scribble 0 (List.replicate 8 0xee))) with
  | .ok w => memIs w (usedAt 0 + 4) (List.replicate 8 0xee) && memIs w (usedAt 0 + 2) (natToLe 0 2)
  | _ => false
-- The device cannot return more than the buffer holds, nor nothing at all.
#guard isDisabled (do let w ← rngLent; step w .rng (.entropyFill 0 (List.replicate 17 0)))
#guard isDisabled (do let w ← rngLent; step w .rng (.entropyFill 0 []))
-- Nothing more to take once the only chain is taken.
#guard isDisabled (do let w ← rngLent; step w .rng (.pop 0))

/-! ## Block: write sector 1, then read it back -/

def blkHdr : Nat := base + 0x10000
def blkData : Nat := base + 0x11000
def blkStatus : Nat := base + 0x12000
def blkBack : Nat := base + 0x13000

def sector : List Byte := (List.range 512).map fun i => BitVec.ofNat 8 (i + 1)

def blkWritten : Outcome World := do
  let w ← bringUp world0 .blk featVersion1 1
  let w ← mem w blkHdr (natToLe 1 4 ++ natToLe 0 4 ++ natToLe 1 8)
  let w ← mem w blkData sector
  let w ← mem w blkStatus [0xff]
  let w ← desc w 0 0 blkHdr 16 1 1
  let w ← desc w 0 1 blkData 512 1 2
  let w ← desc w 0 2 blkStatus 1 2 0
  let w ← offer w 0 0 0
  let w ← step w .blk (.pop 0)
  step w .blk (.blkServe 0 none)

def blkReadBack : Outcome World := do
  let w ← blkWritten
  let w ← mem w blkHdr (natToLe 0 4 ++ natToLe 0 4 ++ natToLe 1 8)
  let w ← desc w 0 1 blkBack 512 3 2
  let w ← offer w 0 1 0
  let w ← step w .blk (.pop 0)
  step w .blk (.blkServe 0 none)

#guard match blkWritten with
  | .ok w => memIs w blkStatus [0] && (w.dev .blk).disk 512 == 1 && (w.dev .blk).disk 511 == 0
  | _ => false
#guard match blkReadBack with
  | .ok w => memIs w blkBack sector && memIs w blkStatus [0] && memIs w (usedAt 0 + 2) (natToLe 2 2)
  | _ => false
-- A request beyond the end of the 8-sector disk is outside the specification.
#guard isUndefined (do
  let w ← bringUp world0 .blk featVersion1 1
  let w ← mem w blkHdr (natToLe 1 4 ++ natToLe 0 4 ++ natToLe 8 8)
  let w ← desc w 0 0 blkHdr 16 1 1
  let w ← desc w 0 1 blkData 512 1 2
  let w ← desc w 0 2 blkStatus 1 2 0
  let w ← offer w 0 0 0
  let w ← step w .blk (.pop 0)
  step w .blk (.blkServe 0 none))

/-- A write of sector 1 and a read of sector `sec`, both taken by the device, neither served. -/
def blkTwo (sec : Nat) : Outcome World := do
  let w ← bringUp world0 .blk featVersion1 1
  let w ← mem w blkHdr (natToLe 1 4 ++ natToLe 0 4 ++ natToLe 1 8 ++ sector)
  let w ← mem w blkStatus [0xff]
  let w ← mem w (base + 0x14000) (natToLe 0 4 ++ natToLe 0 4 ++ natToLe sec 8)
  let w ← desc w 0 0 blkHdr 528 1 1
  let w ← desc w 0 1 blkStatus 1 2 0
  let w ← desc w 0 2 (base + 0x14000) 16 1 3
  let w ← desc w 0 3 blkBack 513 2 0
  let w ← offer w 0 0 0
  let w ← offer w 0 1 2
  let w ← step w .blk (.pop 0)
  step w .blk (.pop 0)

-- Two requests in flight on different sectors: either may be served first.
#guard match (do let w ← blkTwo 2; step w .blk (.blkServe 2 none)) with
  | .ok w => (w.dev .blk).disk 512 == 0 && memIs w (blkBack + 512) [0]
  | _ => false
#guard match (do let w ← blkTwo 2; step w .blk (.blkServe 0 none)) with
  | .ok w => (w.dev .blk).disk 512 == 1
  | _ => false
-- A read and a write of the same sector in flight together: outside the specification, whichever is served.
#guard isUndefined (do let w ← blkTwo 1; step w .blk (.blkServe 2 none))
#guard isUndefined (do let w ← blkTwo 1; step w .blk (.blkServe 0 none))
-- The device may carry out a write it holds without handing it back; a reset
-- then forgets the request, and the disk keeps what was written.
#guard match (do
  let w ← blkTwo 2
  let w ← step w .blk (.blkCommit 0 none)
  let w' ← reg w .blk 0x070 0
  pure (w, w')) with
  | .ok (w, w') => (w.dev .blk).disk 512 == 1 && ((w.dev .blk).queues.all fun q => q.inflight.length == 2)
      && (w'.dev .blk).disk 512 == 1 && ((w'.dev .blk).queues.all fun q => q.inflight.isEmpty)
      && memIs w' blkStatus [0xff]
  | _ => false
-- A read request cannot be committed, and the entropy device holds nothing it may scribble in.
#guard isDisabled (do let w ← blkTwo 2; step w .blk (.blkCommit 2 none))
#guard isDisabled (do let w ← rngLent; step w .rng (.hold 0 0 [0]))
-- A reset of the entropy device while a buffer is lent: the device forgets the buffer.
#guard match (do let w ← rngLent; reg w .rng 0x070 0) with
  | .ok w => (w.dev .rng).status == 0 && ((w.dev .rng).queues.all fun q => q.inflight.isEmpty)
  | _ => false

/-! ## Network: send one frame, receive one frame -/

def txBuf : Nat := base + 0x10000
def rxBuf : Nat := base + 0x11000

def frame : List Byte := (List.range 60).map fun i => BitVec.ofNat 8 (0x40 + i)

def netUp : Outcome World :=
  bringUp world0 .net (featVersion1 + featNetMac) 2

def netSent : Outcome (World × List Event) := do
  let w ← netUp
  let w ← mem w txBuf (List.replicate 12 0 ++ frame)
  let w ← desc w 1 0 txBuf 72 0 0
  let w ← offer w 1 0 0
  let w ← step w .net (.pop 1)
  w.act .net (.netTransmit 0)

def netReceived : Outcome (World × List Event) := do
  let w ← netUp
  let w ← desc w 0 0 rxBuf 2048 2 0
  let w ← offer w 0 0 0
  let w ← step w .net (.pop 0)
  w.act .net (.netReceive 0 (List.replicate 12 0) frame)

#guard match netUp with
  | .ok w => memIs w (qemuVirt.slotBase .net + 0x100) [0x52, 0x54, 0x00, 0x12]
  | _ => false
#guard match netSent with
  | .ok (_, [.netTx sent]) => sent == frame
  | _ => false
#guard match netReceived with
  | .ok (w, [.netRx got]) => got == frame && memIs w (rxBuf + 12) frame
      && memIs w (usedAt 0 + 4) (natToLe 0 4 ++ natToLe 72 4)
  | _ => false
-- A receive buffer too small for a full frame is outside the specification.
#guard isUndefined (do
  let w ← netUp
  let w ← desc w 0 0 rxBuf 1024 2 0
  let w ← offer w 0 0 0
  let w ← step w .net (.pop 0)
  w.act .net (.netReceive 0 (List.replicate 12 0) frame))
-- A frame longer than 1514 bytes is delivered when the buffer has room for it.
#guard match (do
  let w ← netUp
  let w ← desc w 0 0 rxBuf 2048 2 0
  let w ← offer w 0 0 0
  let w ← step w .net (.pop 0)
  w.act .net (.netReceive 0 (List.replicate 12 0) (List.replicate 1515 0))) with
  | .ok (_, [.netRx got]) => got.length == 1515
  | _ => false
-- The outside world cannot deliver a frame that does not fit the buffer.
#guard isDisabled (do
  let w ← netUp
  let w ← desc w 0 0 rxBuf 2048 2 0
  let w ← offer w 0 0 0
  let w ← step w .net (.pop 0)
  w.act .net (.netReceive 0 (List.replicate 12 0) (List.replicate 2037 0)))
-- The network device may write into a receive buffer it holds and keep it;
-- a later reset gives the buffer back without writing anything more.
#guard match (do
  let w ← netUp
  let w ← desc w 0 0 rxBuf 2048 2 0
  let w ← offer w 0 0 0
  let w ← step w .net (.pop 0)
  let w ← step w .net (.hold 0 0 [0xAA, 0xBB])
  let w' ← reg w .net 0x070 0
  pure (w, w')) with
  | .ok (w, w') => w.ram.read rxBuf 2 == [0xAA, 0xBB] && !memIs w rxBuf [0xAA, 0xBB] && memIs w' rxBuf [0xAA, 0xBB]
      && (w'.dev .net).queues.all (fun q => q.inflight.isEmpty) && (w'.dev .net).status == 0
  | _ => false

end RiscvVirt.Smoke
