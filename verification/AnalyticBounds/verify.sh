#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
# After fetching the pinned dependencies, run this script under lake env.
# A preconfigured Lean 4.19 + Mathlib 4.19 shell works as well.
scratch="$(mktemp -d)"
trap 'rm -rf "$scratch"' EXIT
mkdir -p "$scratch/AnalyticBounds"
export LEAN_PATH="$scratch:${LEAN_PATH:-}"
lean --version
if ! lean --version | grep -Fq 'version 4.19.0,'; then echo "Use the pinned Lean version"; exit 1; fi
if grep -nE '(^|[^[:alnum:]_])(sorry|admit|axiom|native_decide|unsafe|extern|implemented_by|opaque)([^[:alnum:]_]|$)' AnalyticBounds.lean AnalyticBounds/*.lean Audit.lean; then exit 1; fi
check_lean_module() {
  lean -DwarningAsError=true -o "$scratch/$1.olean" "$1.lean"
  echo "PASS $1"
}
check_lean_module AnalyticBounds/Harmonic
check_lean_module AnalyticBounds/Cells
check_lean_module AnalyticBounds/Sigma
check_lean_module AnalyticBounds/Primitive
check_lean_module AnalyticBounds/Evaluation
check_lean_module AnalyticBounds/Semiprimes
check_lean_module AnalyticBounds/Gain
check_lean_module AnalyticBounds/Cumulative
check_lean_module AnalyticBounds/Lower
check_lean_module AnalyticBounds/Triangle
check_lean_module AnalyticBounds/Triples
check_lean_module AnalyticBounds/MainTerm
check_lean_module AnalyticBounds/Multiples
check_lean_module AnalyticBounds/Divisors
check_lean_module AnalyticBounds
lean -DwarningAsError=true Audit.lean | tee "$scratch/dependencies.txt"
python3 - "$scratch/dependencies.txt" <<'PY'
from pathlib import Path
import re, sys
out = Path(sys.argv[1]).read_text()
allowed = {"propext","Classical.choice","Quot.sound"}
expected = set(re.findall(r"^#print axioms (\S+)",Path("Audit.lean").read_text(),re.M))
declared = set()
for src in Path("AnalyticBounds").glob("*.lean"):
    text=src.read_text()
    ns=re.search(r"^namespace (.+)",text,re.M).group(1)
    declared.update(ns+"."+n for n in re.findall(r"^theorem (\S+)",text,re.M))
if declared != expected: raise SystemExit("Mismatched theorem inventory")
found = set()
for match in re.finditer(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",out):
    name, args = match.groups()
    found.add(name)
    used={w.strip() for w in (args or "").split(",") if w.strip()}
    if used - allowed: raise SystemExit(name+" uses "+str(used-allowed))
if found != expected: raise SystemExit("Missing or extra results: "+repr(found ^ expected))
print("PASS all",len(found),"local theorem declarations have only standard dependencies.")

PY
