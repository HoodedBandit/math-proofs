"""Check selected LaTeX excerpts and finite arithmetic against the recorded data."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
import re

if not __debug__:
    raise SystemExit("This audit uses assertions. Run Python without -O.")
base=Path(__file__).resolve().parent
log=(base/"audit/multipliers.txt").read_text()
margins=[-Q(x) for x in re.findall(r'^  upper (\S+)$',log,re.M)]
assert len(margins)==27 and min(margins)==Q(436119,1330450000)>Q("0.00032779")
paper=(base/"audit/manuscript-excerpt.txt").read_text()
for term in [r'1\le q<P',r's_0(Y_l-x)\ge2(F-s_0x)',r'436119/1330450000',r'w_*=3.68812']:
    assert term in paper
print("PASS 27 recorded comparison margins and two corrected formulas in the prime-representatives article")
print("This test verifies transcription and finite arithmetic only.")

