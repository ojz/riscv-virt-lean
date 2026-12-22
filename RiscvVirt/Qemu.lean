import RiscvVirt.World

/-!
# Bottom specification: the QEMU configuration that is described

The device facts below were measured from QEMU 11.1.0. Part of them is checked
by the replay test (`tests/replay/basic.S`): that program reads, on QEMU, the
identification registers of the three devices and the largest size of the
first queue of the network device, and `RiscvVirt/Replay.lean` checks that the
model returns the same values. The rest (the vendor of the other two devices,
the other queue sizes, the configuration space: hardware address and disk
size) was read from QEMU's monitor and source and is not checked by a replay.

The configuration they belong to:

    qemu-system-riscv64 -machine virt -cpu rv64 -smp 1 -m 128M -bios none
      -global virtio-mmio.force-legacy=false
      -device virtio-net-device,netdev=n0,mac=52:54:00:12:34:56 -netdev user,id=n0
      -drive file=disk.img,format=raw,if=none,id=d0 -device virtio-blk-device,drive=d0
      -device virtio-rng-device

with a disk image of 2048 sectors (1 MiB).
-/

namespace RiscvVirt

/-- The vendor identifier QEMU reports for its virtio devices ("QEMU" in ASCII). -/
def qemuVendor : Nat := 0x554d4551

/--
Size of RAM with `-m 128M`: the configuration in which the replays were
recorded. The description of the start (`PowerOn.lean`) does not fix the size.
-/
def qemuRamSize : Nat := 0x8000000

def qemuParams : Slot → Params
  | .net =>
    { kind := .net, vendorId := qemuVendor, offered := 0x101_30bf8024, queueNumMax := 256
      config := [0x52, 0x54, 0x00, 0x12, 0x34, 0x56] }
  | .blk =>
    { kind := .blk, vendorId := qemuVendor, offered := 0x101_30006e54, queueNumMax := 256
      config := natToLe 2048 8 }
  | .rng =>
    { kind := .entropy, vendorId := qemuVendor, offered := 0x101_30000000, queueNumMax := 8
      config := [] }

/-- The devices offer every feature the model relies on. -/
theorem qemuParams_wellFormed : World.wellFormed qemuParams = true := by decide

end RiscvVirt
