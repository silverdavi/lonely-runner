"""Exact polygon check for wider angular states. Requires wide_polygons.cpp.
The unaccelerated wide_states.verify is a separate reference implementation.
"""
import os,subprocess
from math import lcm,ceil
from fractions import Fraction as F
from collections import defaultdict
import wide_states as ws
hv=ws.hv
assert __debug__

def integer_terms(atoms,S=10000):
    # Each nonnegative symmetric grid atom is rounded upwards before expanding.
    U=lcm(2,*((a/2).denominator for p in atoms for a in p[:2]))
    out=defaultdict(int)
    for (u,v,k),f in atoms.items():
        C=-ceil(4*f*S/(u*v))
        a,b=int(u*U/2),int(v*U/2)
        c=0 if k else U//2
        for i,j in ((a,b),(b,a)):
            for x,y,w in ((i,j,C),(-i,j,-C),(i,-j,-C)):
                out[x,y,c]+=w
    G=[(a,b,c,w) for (a,b,c),w in out.items() if w]
    return U,S,G

def report(row,sector_range=None,verbose=False,binary=None,scale=10000):
    if not binary:binary=os.environ.get("WIDE_BINARY","./widecheck")
    pair=ws.as_pair_row(row)
    n,M,E,(B,o),_,_,_,H,V,W,Z=pair
    atoms=hv.pairterms(n,V,W,H)
    T=hv.knots(pair)
    cutoff=hv.tailcheck(pair,atoms,T)
    lower=min(F(1)/(u+v) for u,v,k in atoms)
    assert F(1,2**32)<lower<1
    assert sum(w for _,w in Z[0])+16*sum(w for _,w in Z[1])<=B
    U,S,G=integer_terms(atoms,scale)
    ids=list(range(hv.N+1) if sector_range is None else sector_range)
    assert all(0<=j<=hv.N for j in ids)
    job=[(U,S,B,lower,len(G),len(ids)),*G]
    intervals=[]
    for j in ids:
        a=hv.r**j
        b=a*hv.r if j<hv.N else F(0)
        sig=[t[i] if i<len(t) else F(0) for t in T for i in (j,j+1)]
        if j==hv.N:assert not any(sig)
        intervals.append((j,cutoff(j)))
        job.append((*intervals[-1],a,b,*sig))
    payload=''.join(' '.join(map(str,r))+'\n' for r in job)
    cp=subprocess.run([binary],text=True,input=payload,stdout=subprocess.PIPE,check=True)
    rows=[tuple(map(int,x.split())) for x in cp.stdout.splitlines()]
    assert [(j,m) for j,m,*_ in rows]==intervals
    assert all(p>0 and u>=3 and r>=0 for j,m,p,u,r in rows)
    if verbose:
        for r in rows:print("sector",*r,flush=True)
    return tuple(sum(s) for s in zip(*(v[2:] for v in rows)))
