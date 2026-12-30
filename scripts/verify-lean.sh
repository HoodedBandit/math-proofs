#!/usr/bin/env bash
# Run the five independent audits with one Mathlib download.
set -euo pipefail
root="$(cd "$(dirname "$0")/.." && pwd)"
cd "$root/verification/OffsetBounds"
if ! command -v lake >/dev/null; then
    echo 'Lake is missing. Install the Lean toolchain manager elan and run again.' >&2
    exit 1
fi
lake update
lake exe cache get
# Lake may supply relative module search paths. Resolve them before each
# project's verify.sh changes directory and prepends its fresh build directory.
lake env python3 -B - "$root" <<'PY'
import os
from pathlib import Path
import subprocess
import sys

root = Path(sys.argv[1])
env = os.environ.copy()
for key in ("LEAN_PATH", "LEAN_SRC_PATH", "PATH", "LD_LIBRARY_PATH", "DYLD_LIBRARY_PATH"):
    if env.get(key):
        env[key] = os.pathsep.join(os.path.abspath(p) for p in env[key].split(os.pathsep) if p)
for name in ("OffsetBounds", "PairSieve", "PrimeIntervals", "SmoothIntervals", "AnalyticBounds"):
    print(f"\nAuditing {name}", flush=True)
    subprocess.run(["bash", "verify.sh"], cwd=root / "verification" / name,
                   env=env, check=True, stdin=subprocess.DEVNULL)
print("PASS  All five Lean audits completed.")
PY
