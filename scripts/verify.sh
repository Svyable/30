#!/usr/bin/env bash
# From a clean checkout with Lean 4.35.0, Git and Python 3 available.
set -euo pipefail
cd "$(dirname "$0")/.."
mode=${1:-full}
case "$mode" in full|structural) ;; *) echo "usage: bash scripts/verify.sh [full|structural]" >&2; exit 2 ;; esac
pin=7d3db02c24801be01b618a0d6514f565cda2dee4
kit=${RULE30_KIT:-"$PWD/.lake/Rule30PrizeKit"}
if [[ ! -e "$kit" ]]; then
  git clone --quiet https://github.com/WolframInstitute/Rule30PrizeKit.git "$kit"
  git -C "$kit" checkout -q --detach "$pin"
fi
test "$(git -C "$kit" rev-parse HEAD)" = "$pin"
test -z "$(git -C "$kit" status --porcelain --untracked-files=normal -- lean)"
lean --version | grep -F 'version 4.35.0,'
(
  cd "$kit/lean"
  for dep in Rule30SourceEnergy Rule30QuantitativeMaskedJen Rule30VariableBands Rule30Problem3 Rule30Certificates.GateCover Rule30FiniteStrips Rule30WhiteCountGrowth; do
    lake build "Ruliology.CellularAutomata.$dep"
  done
)
python3 scripts/gate_drift.py "$kit"
python3 scripts/equality_data.py --check
python3 scripts/gate_interval.py "$kit"
python3 scripts/build_clock.py --check Thirty/Clock.lean
out="$PWD/.lake/build/lib/lean"
mkdir -p "$out/Thirty"
export LEAN_PATH="$kit/lean/.lake/build/lib/lean:$out"
build_module() {
  echo "Checking $1"
  lean -j1 -DwarningAsError=true -o "$out/$1.olean" "$1.lean"
}
for part in Scan Cone Suffix Balance Kicks Propagation Rays Width Phase Quartic ReturnFront GateDrift Dispatch Coherent Factorial Mean Clock EdgeBias Radix Repair Cancellation Pivot Loss Dilate Translate Progression DiagonalTest Half Clip Envelope Returns Branching Inverse Rank EqualityData EqualityCheck EqualityGraph Drift Structural; do
  build_module "Thirty/$part"
done
RULE30_KIT="$kit" python3 scripts/check_cancellation.py --returns
root=Thirty.Structural
if [[ "$mode" == full ]]; then
  python3 scripts/checkpoints.py
  build_module Thirty/Checkpoints
  # Parallelize independent predictions only. Each group has its own kernel process.
  export out
  seq 0 7 | xargs -P 2 -n 1 bash -c '
    echo "Checking Part$0"
    lean -j1 -DwarningAsError=true -o "$out/Thirty/Part$0.olean" "Thirty/Part$0.lean"'
  for part in Stitch Optimal Residue Cost Deadline LagCheck Spectrum ClipCheck BudgetCheck; do
    build_module "Thirty/$part"
  done
  build_module Thirty
  root=Thirty
fi
python3 scripts/axioms.py "$root"
leanchecker --fresh -v "$root"
echo "Fresh kernel replay passed for $root"
