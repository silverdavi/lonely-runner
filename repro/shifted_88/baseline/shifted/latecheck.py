"""Exact collision sieve for the additional pairs with primes above 43."""
from previous import Q,lines,strip,prove_cells,BASE
from scheduler import blocks,intervals
from math import gcd,prod,lcm
from collections import Counter
from itertools import chain
def additional(name,start):
    items=[]
    for head,deleted,*groups in lines(name):
        i,meta=head.split()
        assert int(i)==start+len(items)
        t,g=map(int,meta.split(':'))
        erase=list(map(int,deleted.split(',')))
        assert len(set(erase))==len(erase)
        I={}
        for row in groups:
            ab,vel=row.split(':')
            a,b=ab.split(',')
            for v in map(int,vel.split(',')):
                assert v not in I and v not in erase
                I[v]=int(a),Q(b)
        E=set(erase)|{v for v in I if v%2==0}
        assert all(v>0 and v%4==0 and v<=2*t for v in E)
        assert all(v>0 for v in I)
        assert len(E)-len(I)==g
        for q in E:prove_cells(q,I)
        H=tuple(sorted({strip(v,[2,3,5,7]) for v in E|I.keys()}))
        p,q,pq=H
        assert pq==p*q and gcd(p,q)==gcd(pq,210)==1
        assert len([v for v in I if v%pq==0])==1
        items.append((t,g,H,E,I))
    return items

def allrows():
    return blocks()+additional('rational.txt',25)+additional('late.txt',31)

def sieve(W,start=31):
    """Return intervals, row numbers and divisors forbidden in their scales."""
    pieces=[]
    for a,b,i,w,H in W:
        if i<start:continue
        assert w==1
        conflicts=set()
        cuts={Q(a),Q(b)}
        for u,v,j,z,F in W:
            if j>i:continue
            for h in H:
                for f in F:
                    if i==j and h<=f:continue
                    l,r=max(a,Q(u*h,f)),min(b,Q(v*h,f))
                    if l<r:
                        e=f//gcd(h,f)
                        cuts.update((l,r))
                        conflicts.add((l,r,e))
        points=sorted(cuts)
        for x,y in zip(points,points[1:]):
            banned={e for l,r,e in conflicts if l<=x<r}
            ban=tuple(sorted(e for e in banned if not any(e!=d and e%d==0 for d in banned)))
            if 1 in ban:continue
            assert all(gcd(e,210)==1 for e in ban)
            pieces.append((x,y,i,ban))
    return pieces

def density_late(pieces):
    total=Q()
    for x,y,i,ban in pieces:
        assert all(gcd(e,f)==1 for e in ban for f in ban if e<f)
        ratio=prod(Q(e-1,e)for e in ban)
        total+=ratio*(1/x-1/y)
    return BASE*total
