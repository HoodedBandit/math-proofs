"""Reproduce the saved Python logs. This step is separate from Lean."""
from pathlib import Path
from subprocess import run
import hashlib
import sys

base = Path(__file__).resolve().parent / 'replay'
files = sorted(base.glob("*.log"))
if len(files) != 2:
    raise SystemExit('Expected all original log files')
for f in files:
    script = f.with_name(f.stem + '_check.py')
    p = run([sys.executable, '-B', '-E', str(script)], cwd=base, capture_output=True, check=True)
    if p.stderr or p.stdout.splitlines() != f.read_bytes().splitlines():
        raise SystemExit('Output changed for '+f.name)
    print("PASS",script.name,hashlib.sha256(p.stdout).hexdigest(),flush=True)
