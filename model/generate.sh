#!/bin/bash
# Regenerate the Lean form of the official RISC-V specification.
#
# Run inside Linux (WSL), from the repository root:   bash model/generate.sh
#
# Inputs, all pinned:
#   - the Sail compiler, built from source at SAIL_COMMIT (model/setup-sail.sh)
#   - the official model, riscv/sail-riscv at RISCV_COMMIT: the last commit
#     whose Lean output upstream's own build accepted (3 November 2026)
#   - model/config.json: which processor is described
#   - model/RiscvExtras.lean: the hand-written part, without axioms
#   - MODULES: the parts of the specification that are included. This is the
#     subset upstream tests with its Lean emulator, plus multiplication and
#     division (M_insts). Everything these parts require comes along
#     automatically, which includes floating point and the hypervisor
#     extension. A name only selects something if it is a leaf of
#     riscv.sail_project: "M" selects nothing, "M_insts" selects the
#     instructions. The replay test fails if an instruction it uses is missing.
#
# Output: model/Sail_RV64, a Lean package. It is committed, so building
# does not need Linux.
set -euo pipefail
SAIL_COMMIT=1bd6e8fd0b29e182a28621be6476a0d4724ace4d
RISCV_COMMIT=9ae1a39d122556fccd2d469665841bb54496aae4
MODULES="M_insts Zca Zicbom_insts Zicboz Zicsr_insts Zicfiss_regs Zimop Zaamo Zicntr Zkr Sscofpmf Zihpm Ssqosid postlude"

HERE="$(cd "$(dirname "$0")" && pwd)"
WORK="${GEN_WORK:-$HOME/gen}"
eval $(opam env) 2>/dev/null || true

sail --version | grep -q "$SAIL_COMMIT" || { echo "sail is not at the pinned commit $SAIL_COMMIT"; exit 1; }

mkdir -p "$WORK"
[ -d "$WORK/sail-riscv" ] || git clone -q https://github.com/riscv/sail-riscv.git "$WORK/sail-riscv"
git -C "$WORK/sail-riscv" fetch -q
git -C "$WORK/sail-riscv" checkout -q "$RISCV_COMMIT"
[ -z "$(git -C "$WORK/sail-riscv" status --porcelain --untracked-files=no)" ] || { echo "sail-riscv checkout is modified"; exit 1; }

OUT="$WORK/out"
rm -rf "$OUT" && mkdir -p "$OUT"
cd "$WORK/sail-riscv/model"
# The flags are those of upstream's build for its executable Lean model.
sail --strict-var --strict-bitvector --strict-exponentials --require-version 0.20.3 \
  -D PRINT_EFFECTS \
  --config "$HERE/config.json" \
  --lean --lean-output-dir "$OUT" --lean-force-output \
  --lean-non-beq-type instruction --lean-non-beq-type instr_info --lean-non-beq-type HartState \
  --lean-non-beq-type ExecutionResult --lean-non-beq-type Step \
  --lean-import-file "$HERE/RiscvExtras.lean" \
  -o Sail_RV64 $MODULES riscv.sail_project

# Replace the generated sources, keeping Lean's build directory so that only
# files whose content changed are rebuilt.
mkdir -p "$HERE/Sail_RV64"
rsync -a --delete --checksum --exclude .lake "$OUT/Sail_RV64/" "$HERE/Sail_RV64/"
echo "generated $(find "$HERE/Sail_RV64" -name '*.lean' | wc -l) Lean files into model/Sail_RV64"
