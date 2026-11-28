#!/usr/bin/env bash
# Re-run the KM-1 certificates from a fresh clone of this repo at HEAD and archive the outputs.
# Usage: bash targets/kuhl-mcginn-pls/cert/run_cert.sh [--lean]
#   Writes cert/KM-1.out and cert/KM-1_x.out (and cert/KM-1_lean.out with --lean).
#   The clone is made with core.autocrlf=false, so tracked scripts are checked out with LF line
#   ends whatever the host setting (see ../.gitattributes). A cert script that is missing from the
#   clone, or whose working-tree copy differs from the committed blob, is copied in from this
#   working tree and the output header says so; each script prints its own sha256, so the
#   archived run is tied to exact file contents either way.
#   The Lean check runs in the working tree (a fresh clone has no Mathlib build cache).
set -uo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
root="$(cd "$here/../../.." && pwd)"
scratch="${TMPDIR:-/tmp}/km1_fresh_$$"
rm -rf "$scratch"
git -c core.autocrlf=false clone -q -c core.autocrlf=false "$root" "$scratch" || { echo "clone failed"; exit 1; }
commit="$(git -C "$scratch" rev-parse HEAD)"
mkdir -p "$scratch/targets/kuhl-mcginn-pls/cert"
tracked=""
for f in KM-1.py KM-1_x.js; do
  dst="$scratch/targets/kuhl-mcginn-pls/cert/$f"
  if [ ! -f "$dst" ]; then
    cp "$here/$f" "$dst"; tracked="$tracked $f=working-tree(not in commit);"
  elif ! cmp -s "$here/$f" "$dst"; then
    cp "$here/$f" "$dst"; tracked="$tracked $f=working-tree(differs from commit);"
  else
    tracked="$tracked $f=committed;"
  fi
done
run() {  # run <outfile> <cmd...>
  local out="$1"; shift
  {
    echo "# run_cert.sh: fresh clone of $root at commit $commit (clone dir $scratch)"
    echo "# cert scripts used:$tracked (working-tree copies are hashed in the output below)"
    echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "# command: (cd <clone>/targets/kuhl-mcginn-pls/cert && $*)"
    echo "# python: $(python --version 2>&1); node: $(node --version 2>&1); git: $(git --version)"
    echo "# os: $(uname -a)"
    local t0=$(date +%s)
    (cd "$scratch/targets/kuhl-mcginn-pls/cert" && "$@") 2>&1
    local rc=$?
    echo "# exit code: $rc; wall time: $(( $(date +%s) - t0 )) s"
  } > "$here/$out"
  tail -1 "$here/$out"; grep -E '^(PASS|FAIL)$' "$here/$out"
}
run KM-1.out python KM-1.py
run KM-1_x.out node KM-1_x.js
if [ "${1:-}" = "--lean" ]; then
  {
    echo "# command: bash scripts/lean_check.sh KuhlMcGinn   (working tree $root, HEAD $(git -C "$root" rev-parse HEAD))"
    echo "# date: $(date -u +%Y-%m-%dT%H:%M:%SZ)"
    echo "# Main.lean sha256: $(sha256sum "$root/lean/Pipeline/KuhlMcGinn/Main.lean" | cut -d' ' -f1)"
    echo "# generator: python targets/kuhl-mcginn-pls/cert/km1_lean_gen.py lean/Pipeline/KuhlMcGinn/Main.lean"
    echo "# toolchain: $(cat "$root/lean/lean-toolchain"); mathlib rev: $(grep -B1 '"name": "mathlib"' "$root/lean/lake-manifest.json" | grep -m1 '"rev"' | tr -d ' ,')"
    t0=$(date +%s)
    (cd "$root" && bash scripts/lean_check.sh KuhlMcGinn) 2>&1 | grep -v "designed for use with the module system"
    echo "# wall time: $(( $(date +%s) - t0 )) s"
  } > "$here/KM-1_lean.out"
  tail -2 "$here/KM-1_lean.out"
fi
rm -rf "$scratch"
