import RiscvVirt.Format

/-!
# Bottom specification: the flattened device tree, read for its memory

`fdtMemory` describes, as a format (`RiscvVirt/Format.lean`), a flattened
device tree blob as the Devicetree Specification (release v0.4, chapter 5)
lays it out, and what is read from it: the base and the size of the memory.
This file is TRUSTED: the description of the moment the
image starts (`RiscvVirt/PowerOn.lean`) says that the tree the emulator
leaves in memory, read by this description, names the memory the machine
really has. So this file is the meaning of "the memory of a tree"; read it
against the specification. The same description can be handed to a
parser generator, so that there is one description of the format, not two.

Where this description departs from other readers of device trees, on trees
the emulator does not produce: a memory node is found by its name only, not
by `device_type`; a `status` property is not looked at; when a cell count is
given twice among the root's properties, the last one counts.

Some blobs that the specification calls invalid are accepted: padding bytes
that are not zero, a property that comes after a child node (outside the
root's own properties), blocks that overlap, any last compatible version up
to 17, and whatever the memory reservation block holds. This is on purpose.
The description is an assumption about the tree the emulator leaves; accepting
more trees makes that assumption weaker, never stronger.

## What is checked

The header: the magic number 0xD00DFEED; the version at least 17 and the
last compatible version at most 17 (the layout described here is version
17's); the input is at least `totalsize` bytes long; the structure block and
the strings block (offset plus size) lie inside `totalsize`; both start at
or after the 40 bytes of the header; the structure block starts at a
multiple of four. The memory reservation block is not looked at.

The structure block, in a window of exactly its size, token by token, each
token a big-endian 32-bit number at a multiple of four from the start of the
blob:

* first, any number of NOP tokens (4), then BEGIN_NODE (1) of the root, whose
  name must be empty;
* then the root's own properties, each PROP (3) followed by the value's
  length and the offset of its name in the strings block, then the value,
  padded to a multiple of four; NOP tokens may come between them; the first
  token that is neither PROP nor NOP ends them;
* then tokens until the root's node is closed, with a depth counter (the
  root's own properties are at depth 1, those of its children at depth 2):
  BEGIN_NODE raises the depth and is followed by the node's name, a run of
  non-zero bytes ended by a zero, at most 256 bytes with the zero, padded to
  a multiple of four; END_NODE (2) lowers it; PROP is as above; NOP is passed
  over; any other token, END (9) included, makes the blob malformed;
* every property's name must be, in the strings block, a run of at most 31
  non-zero bytes ended by a zero (the specification's limit), not running
  past the end of the strings block;
* after the root's node, any number of NOP tokens, then END; then the
  structure block must be at its end. So a second root, an END_NODE too
  many or too few, or END inside a node makes the blob malformed.

## What is read: the memory of a tree

* `#address-cells` and `#size-cells` of the root: properties with those
  names among the root's own properties, which the specification places
  before the root's children; each must be four bytes long. If one is
  missing, the specification's default applies: 2 and 1. If one appears
  more than once, the last counts. A property of the root that comes after
  a child node (which the specification does not allow) is checked like any
  other property and does not count as a cell count.
* The memory nodes: the children of the root (depth 2) whose name is
  exactly `memory` or starts with `memory@`.
* Their `reg` properties: the properties named `reg` of a memory node
  (properties of the memory node itself, not of nodes inside it). If there
  is none, the blob is refused.
* The memory: the first entry of the FIRST of those `reg` properties in the
  order of the blob: the base, `#address-cells` big-endian 32-bit words,
  then the size, `#size-cells` words. Only 1 or 2 words are supported for
  each; any other count refuses the blob, as does a `reg` shorter than one
  entry.

A tree may say more than that: several memory nodes, several `reg`
properties, or several entries in one `reg`. The reader then still delivers
the first entry of the first `reg`, and says that there was more: slot
`regCount` holds the number of `reg` properties of all memory nodes
together, and slot `regLen` the length in bytes of the `reg` value
delivered (more than one entry if it exceeds four times the two cell counts
together). A caller that wants a tree with exactly one region checks
`regCount = 1` and that `regLen` is one entry. Nodes recognised by
`device_type = "memory"` alone are not looked for.

The description is laid out for a parser generator: the body of each loop and the
first branch of each `ite` must stay below about a thousand instructions
(a limit of the generator, which is not trusted). That is why the root's
properties have a loop of their own (only there are the two cell-count names
compared), why a memory node's `reg` is recognised with one weighted
comparison, and why long pieces are second branches.

The results are in the slots `base` and `size` (and the ones above).
-/

namespace RiscvVirt.Parse

open RiscvVirt

namespace Fdt

/-! ## Slots -/

def tok : Nat := 0        -- the token just read
def depth : Nat := 1      -- the depth of nesting
def plen : Nat := 2       -- a property's value length
def pname : Nat := 3      -- a property's name offset
def isAC : Nat := 4       -- the property is `#address-cells`
def isSC : Nat := 5       -- the property is `#size-cells`
def isReg : Nat := 6      -- the property is `reg`
def vpos : Nat := 7       -- where a property's value is
def vlen : Nat := 8       -- its length
def acells : Nat := 9     -- the root's `#address-cells`
def scells : Nat := 10    -- the root's `#size-cells`
def isMem0 : Nat := 11    -- the node's name is `memory`
def isMem1 : Nat := 12    -- the node's name starts with `memory@`
def stop : Nat := 13      -- the root's own properties are over
def inMem : Nat := 14     -- the current child of the root is a memory node
def regCount : Nat := 15  -- the number of `reg` properties of memory nodes
def regPos : Nat := 16    -- where the first one's value is
def regLen : Nat := 17    -- its length
def base : Nat := 18      -- the memory's base
def size : Nat := 19      -- the memory's size
def total : Nat := 20     -- the header's `totalsize`
def offStruct : Nat := 21 -- `off_dt_struct`
def offStr : Nat := 22    -- `off_dt_strings`
def sizeStr : Nat := 23   -- `size_dt_strings`
def sizeStruct : Nat := 24 -- `size_dt_struct`
def scratch : Nat := 25   -- values checked and not kept
def rootName : Nat := 26  -- position of the root's name
def rootLen : Nat := 27   -- its length

/-! ## Constants -/

/-- `memory`, then a zero byte. -/
def sMemory0 : List Byte := [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x00]
/-- `memory@` -/
def sMemory1 : List Byte := [0x6D, 0x65, 0x6D, 0x6F, 0x72, 0x79, 0x40]
/-- `#address-cells`, then a zero byte. -/
def sAddressCells : List Byte :=
  [0x23, 0x61, 0x64, 0x64, 0x72, 0x65, 0x73, 0x73, 0x2D, 0x63, 0x65, 0x6C, 0x6C, 0x73, 0x00]
/-- `#size-cells`, then a zero byte. -/
def sSizeCells : List Byte := [0x23, 0x73, 0x69, 0x7A, 0x65, 0x2D, 0x63, 0x65, 0x6C, 0x6C, 0x73, 0x00]
/-- `reg`, then a zero byte. -/
def sReg : List Byte := [0x72, 0x65, 0x67, 0x00]

/-- The bytes of a text, one per character (ASCII only), for checking the constants. -/
def ascii (s : String) : List Byte := s.toList.map fun ch => BitVec.ofNat 8 ch.toNat

#guard sMemory0 == ascii "memory" ++ [0]
#guard sMemory1 == ascii "memory@"
#guard sAddressCells == ascii "#address-cells" ++ [0]
#guard sSizeCells == ascii "#size-cells" ++ [0]
#guard sReg == ascii "reg" ++ [0]

/-! ## Pieces -/

open Fmt2 in
/-- A big-endian 32-bit number. -/
def be4 (r : Role2) : Fmt2 := .num .b4 true r

/-- `c` must hold. -/
def need (c : Cnd) : Fmt2 := .ite c .nop .fail

/-- Slot `i` equals `v`. -/
def is (i v : Nat) : Cnd := .eq (.slot i) (.const v)

/-- `f` when slot `i` equals `v`, otherwise nothing. -/
def when (i v : Nat) (f : Fmt2) : Fmt2 := .ite (is i v) f .nop

/-- Slot `i` plus one. -/
def incr (i : Nat) : Fmt2 := .set i (.add (.slot i) (.const 1))

/-- Several pieces in a row. -/
def seqs : List Fmt2 → Fmt2
  | [] => .nop
  | [f] => f
  | f :: fs => .seq f (seqs fs)

/-- The header, its values into slots. -/
def header : Fmt2 := seqs [
  be4 (.expect 0xD00DFEED),
  be4 (.keep total),
  be4 (.keep offStruct),
  be4 (.keep offStr),
  be4 .skip,                              -- off_mem_rsvmap
  be4 (.keepIf 17 0xFFFFFFFF scratch),    -- version
  be4 (.keepIf 0 17 scratch),             -- last_comp_version
  be4 .skip,                              -- boot_cpuid_phys
  be4 (.keep sizeStr),
  be4 (.keep sizeStruct)]

/-- The header's values against each other and against the input. -/
def checks : Fmt2 := seqs [
  .at (.const 0) (.slot total) 0 .nop,     -- the input has `totalsize` bytes
  need (.le (.add (.slot offStruct) (.slot sizeStruct)) (.slot total)),
  need (.le (.add (.slot offStr) (.slot sizeStr)) (.slot total)),
  need (.le (.const 40) (.slot offStruct)),
  need (.le (.const 40) (.slot offStr)),
  need (.eq (.alignUp 4 (.slot offStruct)) (.slot offStruct))]

/-- A token. -/
def token : Fmt2 := be4 (.keep tok)

/--
A big number, larger than any depth or count, for comparing several slots at
once. `prop` tests "is a `reg`, in a memory node, at depth 2" as one equation,
`big * (2 * isReg + inMem) + depth = 3 * big + 2`. That is the same as the
three tests together because `isReg` is 0 or 1, `inMem` is 0 or 1 (it adds two
tests on a node name that cannot both hold), and the depth is below 2^32, so
below `big`.
-/
def big : Nat := 2 ^ 40

/-- A property's name, looked up in the strings block: the tests, then the name must end within 32 bytes. -/
def nameAt (tests : List Fmt2) : Fmt2 :=
  .at (.add (.slot offStr) (.slot pname)) (.add (.slot offStr) (.slot sizeStr)) 32 (seqs (tests ++ [.cstr 32 .skip]))

/-- After PROP, among the root's own properties: the cell counts are read here. -/
def rootProp : Fmt2 := seqs [
  be4 (.keep plen),
  be4 (.keep pname),
  nameAt [.test isAC sAddressCells, .test isSC sSizeCells],
  .ite (.eq (.add (.slot isAC) (.slot isSC)) (.const 0)) (.bytes (.slot plen) .skip)
    (.seq (need (is plen 4)) (.ite (is isAC 1) (be4 (.keep acells)) (be4 (.keep scells)))),
  .padTo 4]

/-- One token among the root's own properties; a token other than PROP and NOP ends them. -/
def rootStep : Fmt2 :=
  .seq token (.ite (.le (.slot tok) (.const 2)) (.set stop (.const 1))
    (.ite (is tok 4) .nop (.seq (need (is tok 3)) rootProp)))

/-- After BEGIN_NODE: one deeper; for a child of the root, whether it is a memory node; the name. -/
def beginNode : Fmt2 := seqs [
  incr depth,
  when depth 2 (seqs [
    .test isMem0 sMemory0,
    .test isMem1 sMemory1,
    .set inMem (.add (.slot isMem0) (.slot isMem1))]),
  .cstr 256 .skip,
  .padTo 4]

/-- After PROP, below the root: a `reg` of a memory node (depth 2) is counted, and the first one kept. -/
def prop : Fmt2 := seqs [
  be4 (.keep plen),
  be4 (.keep pname),
  nameAt [.test isReg sReg],
  .bytes (.slot plen) (.slice vpos vlen),
  .padTo 4,
  .ite (.eq (.add (.mulConst big (.add (.mulConst 2 (.slot isReg)) (.slot inMem))) (.slot depth)) (.const (3 * big + 2)))
    (.seq (when regCount 0 (.seq (.set regPos (.slot vpos)) (.set regLen (.slot vlen)))) (incr regCount)) .nop]

/-- What a token below the root's properties does. -/
def dispatch : Fmt2 :=
  .ite (is tok 4) .nop (.ite (is tok 1) beginNode (.ite (is tok 2) (.sub depth (.const 1))
    (.seq (need (is tok 3)) prop)))

/-- The structure block. -/
def structBlock : Fmt2 := seqs [
  .find (.seq token (.ite (is tok 4) .nop (need (is tok 1)))) tok (.const 1),
  .cstr 256 (.slice rootName rootLen),
  need (is rootLen 0),
  .padTo 4,
  .set depth (.const 1),
  .find rootStep stop (.const 1),
  -- the token that ended the root's properties
  .ite (is tok 1) beginNode (.ite (is tok 2) (.sub depth (.const 1)) .fail),
  .ite (is depth 0) .nop (.find (.seq token dispatch) depth (.const 0)),
  .find (.seq token (.ite (is tok 4) .nop (need (is tok 9)))) tok (.const 9)]

/-- A number of `#cells` words, big-endian, into slot `out`. -/
def cells (count out : Nat) : Fmt2 :=
  .ite (is count 1) (be4 (.keep out))
    (.ite (is count 2) (.num .b8 true (.keep out)) .fail)

end Fdt

open Fdt in
/-- The flattened device tree, read for its memory (see the top of this file). -/
def fdtMemory : Fmt2 := seqs [
  header,
  checks,
  .set acells (.const 2),
  .set scells (.const 1),
  .set scratch (.slot offStruct),
  .sub scratch (.const 40),
  .bytes (.slot scratch) .skip,                 -- to the structure block
  .window (.slot sizeStruct) true structBlock,
  need (.le (.const 1) (.slot regCount)),
  .at (.slot regPos) (.add (.slot regPos) (.slot regLen)) 16
    (.seq (cells acells base) (cells scells size))]

end RiscvVirt.Parse
