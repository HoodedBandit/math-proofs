"""Compare all generated integer rows and penalties with the original rational certificate."""
from fractions import Fraction
from pathlib import Path
import re
import sys

root = Path(__file__).resolve().parent
sys.dont_write_bytecode = True
sys.path.insert(0, str(root/'replay'))
import isolated_stars_check as stars

src = (root/'SmoothIntervals'/'Stars.lean').read_text()
rows = [[int(y) for y in x.split(', ')] for x in re.findall(r'⟨([0-9, ]+)⟩',src)]
if len(rows) != 23:
    raise SystemExit('Wrong table length')
for (g,den,*scaled),(k,*actual),p in zip(rows,stars.ROWS,stars.penalties(),strict=True):
    if g != k or [Fraction(x,den) for x in scaled] != [*actual,p]:
        raise SystemExit(f'Mismatch at {g}')
print('PASS 23 rows, 7 coefficients and 1 penalty per row')
