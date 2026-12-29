"""Finite, greedy, stand-alone test of the strict 1/88 threshold.
Only data and the older template checkers are imported from the preceding round.
No assumed density, infinite schedule, sieve or optimal packing is used.
"""
from fractions import Fraction as Q
from math import prod,gcd
from pathlib import Path
from bisect import bisect_right
from collections import defaultdict
import sys

here=Path(__file__).resolve().parent
sys.path.insert(0,str(here.parent/"baseline/shifted"))
from previous import read_patterns,menu_data,strip
from latecheck import allrows

def new_rules(path):
    for line in Path(path).read_text().splitlines():
        if not line or line.startswith('#'):continue
        start,*rest=line.split('|')
        gone=list(map(int,rest[0].split(',')))
        E=set(gone)
        assert len(E)==len(gone)
        phase={}
        for expr in rest[1:]:
            pair,nums=expr.split(':')
            a,b=map(Q,pair.split(','))
            for v in map(int,nums.split(',')):
                assert v>0 and v not in phase and v not in E
                phase[v]=(a,b)
                if v%2==0:E.add(v)
        support=E.union(phase)
        H=tuple(sorted({strip(v,(2,3,5,7)) for v in support}))
        yield int(start),len(E)-len(phase),H,E,phase

def validate(T,g,H,E,I):
    assert set(H)=={strip(v,[2,3,5,7]) for v in E.union(I)}
    assert g==len(E)-len(I)>0
    assert all(v>0 and (v%2 or v in E) for v in I)
    for q in E:
        assert 0<q<=2*T and q%4==0
        for k in (1,3):
            # Work directly with v*t = v*(k+delta*z)/q, -1 <= z <= 1.
            choices=[]
            for v,(a,b) in I.items():
                if (Q(v*k,q)+Q(a,4)).denominator==1:
                    choices.append(((-1-Q(b,4))*q/v,(1-Q(b,4))*q/v))
            r=Q(-1)
            while r<1:
                s=max((b for a,b in choices if a<=r),default=r)
                assert s>r,(q,k,r)
                r=s

def baseline():
    moves=menu_data(read_patterns(extended=True))
    cap=10**9
    times={0}
    for t,_,_ in moves:
        while t<=cap:
            times.add(t)
            t*=7
    jump=[]
    for x in sorted(times):
        best=max((v+bisect_right(jump,x//7**span) for t,v,span in moves if t<=x),default=0)
        assert best>=len(jump)
        jump.extend([x]*(best-len(jump)))
    return jump

def choose(active):
    # Greedy: take the largest weight first, breaking ties by the number
    # of conflicting alternatives, then lexicographically by occupied labels.
    touch=defaultdict(set)
    for r in active:
        for h in r[1]:touch[h].add(r)
    vals=[]
    for r in active:
        blocked=set().union(*(touch[h] for h in r[1]))
        vals.append((-r[0],len(blocked),r[1]))
    used=set()
    total=0
    for neg,_,H in sorted(vals):
        if used.isdisjoint(H):
            used.update(H)
            total-=neg
    return total

def main(M,path):
    J=baseline()
    rules=allrows()+list(new_rules(path))
    windows=[]
    primes=set()
    for i,(T,g,H,E,I) in enumerate(rules):
        validate(T,g,H,E,I)
        assert 624<=T and len(J)>g
        for v in H:
            assert gcd(v,210)==1
            for p in range(2,v+1):
                if v%p==0:
                    primes.add(p)
                    while v%p==0:v//=p
                if v==1:break
        cuts=sorted({T}|{h*j for h in H for j in J[:g] if h*j>T})
        def w(x):return g-sum(bisect_right(J,x//h) for h in H)
        assert w(cuts[-1])<=0
        for x,y in zip(cuts,cuts[1:]):
            if w(x)>0: windows.append((x,y,w(x),H,i))
    P=sorted(primes)
    Y=(M+1)*624
    def scales(v=1,k=0):
        yield v
        for j in range(k,len(P)):
            if v*P[j]>M:break
            yield from scales(v*P[j],j)
    changes=defaultdict(list)
    for m in scales():
        for a,e,w,H,i in windows:
            if a*m>=Y:continue
            row=w,tuple(m*h for h in H),i,m
            changes[a*m].append((1,row))
            changes[min(Y,e*m)].append((-1,row))
    active=set()
    by=defaultdict(set)
    def local(labels):
        todo=list(labels)
        seen=set()
        rows=set()
        while todo:
            h=todo.pop()
            if h in seen:continue
            seen.add(h)
            for r in by[h]:
                if r not in rows:
                    rows.add(r)
                    todo.extend(r[1])
        return choose(rows)
    total=Q(0)
    prev=1
    current=0
    for x,L in sorted(changes.items()):
        total+=current*Q(x-prev,x*prev)
        if x==Y:break
        labels={h for sign,r in L for h in r[1]}
        current-=local(labels)
        for sign,r in sorted(L):
            if sign==1:
                assert r not in active
                active.add(r)
                for h in r[1]:by[h].add(r)
            else:
                active.remove(r)
                for h in r[1]:by[h].remove(r)
        current+=local(labels)
        assert current>=0
        prev=x
    base=Q(8,35)*sum(Q(1,j) for j in J)
    alpha=base+total*Q(8,35)*prod(Q(p-1,p) for p in P)
    print("helpers",len(rules),"ordinary jumps",len(J),"primes",len(P))
    print("scale cap",M,"root cap",Y,"endpoints",len(changes))
    print("seed density",alpha)
    print("reciprocal",float(1/alpha-1))
    assert 89*alpha>1
    if M==1000000:assert 1/alpha-1<Q(87965,1000)
    print("PASS")

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    main(int(sys.argv[1]) if len(sys.argv)>1 else 120000,
         sys.argv[2] if len(sys.argv)>2 else here.parent/"shifted/rules.txt")
