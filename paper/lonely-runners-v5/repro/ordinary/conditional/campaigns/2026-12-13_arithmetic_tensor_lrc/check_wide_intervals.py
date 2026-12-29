"""Check the saved interval rows. See WIDE_STATES.md for compilation.
The default checks every polygon and requires full interval coverage.
"""
from fractions import Fraction as F
import sys
import wide_states as ws
import wide_exact
import prices564
import prices565
import prices565_signals
import prices565_middle
import prices5649_bridge
assert __debug__

L=F(5649,5000)
old=ws.old

def register(signals):
    for key,s in signals.items():
        assert key not in old.sigdata or old.sigdata[key]==s
        old.sigdata[key]=s

def rows():
    register(prices565_signals.signals)
    register(prices5649_bridge.signals)
    table=[]
    for file in (prices565,prices565_signals,prices565_middle,prices5649_bridge):
        for name,row in file.rows.items():
            if name=="g655":
                row=row.copy()
                row[2]=[655000000,692000000]
            table.append((name,row))
    last=prices564.table[10].copy()
    last[1]=list(range(last[0]+1))
    last[2]=[1044000000,1129800000]
    table.append(('last564',last))
    return sorted(table,key=lambda r:r[1][2][0])

def run(args):
    first=old.prices[0].copy()
    first[2]=[54*old.den//100,61*old.den//100]
    old.state_tests([first],L-1,allrows=False)
    left=610000000
    gaps=[]
    table=rows()
    names={'first'}|{name for name,row in table}
    assert set(args)<=names|{'states'}
    wanted=names if not args else set(args)
    if "first" in wanted:print('first',old.verify(first),flush=True)
    for name,row in table:
        lo,hi=row[2]
        if left<lo:gaps.append((left,lo))
        assert hi>left
        left=hi
        count,margins=ws.states(row,L)
        print(name,lo,hi,count,[int(z*10**6) for z in margins],flush=True)
        if name in wanted:
            print('polygon check',name,wide_exact.report(row),flush=True)
    assert left==1129800000 and not gaps, (left,gaps)
    print("No mass interval gaps")
    if not args: print("All pairs, states and intervals passed for radius .5649/k")
    return gaps

if __name__=='__main__':
    run(sys.argv[1:])
