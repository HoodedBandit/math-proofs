"""Verify this edition's bytes, compare archived Lean inventories and replay arithmetic."""
from collections import Counter
from hashlib import sha256
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[1]
PROJECTS = {"OffsetBounds": 59, "PairSieve": 36, "PrimeIntervals": 52, "SmoothIntervals": 32, "AnalyticBounds": 169}
STANDARD = {"propext", "Classical.choice", "Quot.sound"}


def require(ok, detail):
    if not ok:
        raise SystemExit(f"FAILED: {detail}")


def check_files():
    seen = set()
    for line in (ROOT / "SHA256SUMS").read_text(encoding="utf-8").splitlines():
        digest, name = line.split("  ", 1)
        path = ROOT / name
        require(path.resolve().is_relative_to(ROOT) and not path.is_symlink(), name)
        require(name not in seen and path.is_file(), f"missing or repeated file {name}")
        require(sha256(path.read_bytes()).hexdigest() == digest, f"hash mismatch for {name}")
        seen.add(name)
    require(len([p for p in seen if p.endswith(".lean")]) == 78, "Lean file count")
    require(len([p for p in seen if p.endswith(".pdf")]) == 4, "PDF count")
    print(f"PASS  {len(seen)} release files match SHA256SUMS", flush=True)


def check_audit(project, size):
    here = ROOT / "verification" / project
    audit = (here / "Audit.lean").read_text(encoding="utf-8")
    if project == "AnalyticBounds":
        audit += (here / "AuditPrime.lean").read_text(encoding="utf-8")
    requested = re.findall(r"^#print axioms (\S+)", audit, re.M)
    declared = []
    # Each source module in these projects uses one namespace.
    for path in sorted((here / project).glob("*.lean")):
        source = path.read_text(encoding="utf-8")
        namespaces = re.findall(r"^namespace (\S+)", source, re.M)
        require(len(namespaces) == 1, f"review namespace format in {path.name}")
        declared.extend(namespaces[0] + "." + name
                        for name in re.findall(r"^theorem (\S+)", source, re.M))
    log = (here / "audit/kernel.txt").read_text(encoding="utf-8")
    records = re.findall(r"^'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", log, re.M)
    for name, deps in records:
        used = {item.strip() for item in deps.split(",") if item.strip()}
        require(used <= STANDARD, f"{name} uses {used - STANDARD}")
    require(len(set(declared)) == len(declared) == size, f"{project} theorem count")
    require(Counter(declared) == Counter(requested) == Counter(k for k, _ in records),
            f"{project} source, audit commands and log disagree")
    print(f"PASS  {project} matches {size} archived theorem entries", flush=True)
    return set(declared)


def main():
    require(sys.version_info >= (3, 10), "use Python 3.10 or later")
    check_files()
    names = set()
    for project, size in PROJECTS.items():
        names.update(check_audit(project, size))
    require(len(names) == 343, "distinct theorem count")
    print("PASS  343 distinct names across the five archived audits", flush=True)
    for project, checks in [
        ("PairSieve", ["check_manuscript.py"]),
        ("PrimeIntervals", ["check_manuscript.py", "replay.py"]),
        ("SmoothIntervals", ["check_table.py", "check_manuscript.py", "replay.py"]),
    ]:
        for script in checks:
            print(f"Checking {project}/{script}", flush=True)
            subprocess.run([sys.executable, "-E", "-B", "-X", "utf8", script],
                           cwd=ROOT / "verification" / project, check=True)
    print("PASS  Offline checks complete. Run bash scripts/verify-lean.sh for a fresh Lean audit.")


if __name__ == "__main__":
    main()
