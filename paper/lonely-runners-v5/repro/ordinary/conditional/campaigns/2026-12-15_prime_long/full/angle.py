"""Endpoint adjustment for the arithmetic height-price vacancy input."""
import sys
from pathlib import Path
from fractions import Fraction as F

assert __debug__
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "campaigns" / "2026-12-13_arithmetic_tensor_lrc"))
import check_wide_intervals as ref

L = F(1129846,10**6)
assert L-1 < F(13,100)
assert sys.argv[1:] in ([],["--pairs"])
pairs = len(sys.argv) == 2

old = ref.old
first = old.prices[0].copy()
first[2] = [54*old.den//100,61*old.den//100]
old.state_tests([first],L-1,allrows=False)
if pairs:
    print("first",old.verify(first),flush=True)
left=610_000_000
assert ref.ws.den == 10**9
for name,original in ref.rows():
    row = original.copy()
    lo,hi=row[2]
    B,o=row[3]
    if name=="bridge692":
        hi=709_055_000
        o-=5_400
    if name=="bridge708":
        lo=709_055_000
        o-=4_980
    if name=="last564":
        hi=1_129_846_000
    assert lo==left and hi>lo
    row[2]=[lo,hi]
    row[3]=(B,o)
    count,margins=ref.ws.states(row,L)
    print(name,lo,hi,count,*[int(z*10**9) for z in margins],flush=True)
    left=hi
    if pairs:
        print("pairs",name,ref.wide_exact.report(row),flush=True)
assert left==ref.ws.den*L
print('Passed at',L/2)
