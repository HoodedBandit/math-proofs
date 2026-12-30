"""Check selected LaTeX excerpts and finite arithmetic against the recorded data."""
from pathlib import Path
from fractions import Fraction as Q
from math import comb
import re

if not __debug__:
    raise SystemExit("This audit uses assertions. Run Python without -O.")
base=Path(__file__).resolve().parent
src=(base/'audit/manuscript-excerpt.txt').read_text()
lean=(base/'SmoothIntervals/Stars.lean').read_text()
rows=[[int(y) for y in x.split(', ')] for x in re.findall(r'⟨([0-9, ]+)⟩',lean)]
table=[[Q(y.strip()) for y in x.rstrip("\\").split("&")] for x in src.splitlines() if re.match(r'^\d+ & ',x) and x.count('&')==7]
assert len(rows)==len(table)==23
count=0
for (start,den,*ints),(g,c,u,v,t,l,m,n) in zip(rows,table,strict=True):
    assert start==g and [Q(i,den) for i in ints[:-1]]==[c,u,v,t,l,m,n]
    lam=Q(0)
    for E in range(2):
        for i in range(5):
            a0=E*(c-2*i)+u*comb(i,2)-l*comb(i,3)
            a1=v*i-m*comb(i,2)-E
            a2=t-n*i
            def slack(j):
                return a0+j*a1+comb(j,2)*a2
            if i==4:
                assert slack(0)>=0
            else:
                # Check the full tail analytically via its forward difference.
                assert a2>=0 and a1+64*a2>=0
                assert min(slack(j) for j in range(65))>=0
                if i>0:
                    lam=max(lam,(t-slack(2))/i)
                else:
                    assert slack(2)>=t
            count+=1
    assert Q(ints[-1],den)==lam and 0<=lam<=t
assert count==230
print("PASS manuscript and Lean agree on 23 rows, all 230 tests, penalties and unbounded tails")
terms=[(1 if d=='lower' else -1)*int(n.replace('\\,','')) for d,n in re.findall(r'& (lower|upper) & ([\d\\,]+)\\\\',src)]
assert len(terms)==9 and sum(terms[:-1])==terms[-1]==4048
assert terms[:-1]==[21158410,-13651450,-7889298,73651,116370,20396,82968,93001]
print("PASS conservative surplus",terms[-1],"billionths")
