"""Exact .565 endpoint and positive-part operator checks. See CAP.md."""
from collections import defaultdict
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import os
import subprocess
import sys

assert __debug__
root = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(root / "campaigns" / "2026-12-13_arithmetic_tensor_lrc"))
import check_wide_intervals as ref

L = F(113,100)
assert ref.ws.den == 10**9
hv = ref.ws.hv
old = ref.old
margin_adjustments = {
    # interval in mass units of 1e-9, offset rebate, threshold drop, gain
    "g655": (655000000,694700000,0,600000,380000),
    "bridge692": (694700000,708170000,5400,800000,318000),
    "bridge708": (708170000,729000000,4980,800000,400000),
}

def residual(row,eps,binary):
    """Reuse the original small-radius and tail proofs at the lower level."""
    pair = ref.ws.as_pair_row(row)
    n,_,_,(B,o),_,_,_,H,V,W,Z=pair
    B -= eps
    pair[3] = (B,o)
    atoms=hv.pairterms(n,V,W,H)
    T=hv.knots(pair)
    cutoff=hv.tailcheck(pair,atoms,T)
    lower=min(F(1)/(u+v) for u,v,k in atoms)
    assert F(1,2**32)<lower<1
    assert sum(w for _,w in Z[0])+16*sum(w for _,w in Z[1])<=B
    U,S,G=ref.wide_exact.integer_terms(atoms)
    job=[(U,S,B,lower,len(G),hv.N+1),*G]
    intervals=[]
    for j in range(hv.N+1):
        a=hv.r**j
        b=a*hv.r if j<hv.N else F(0)
        sig=[t[i] if i<len(t) else F(0) for t in T for i in (j,j+1)]
        if j==hv.N:
            assert not any(sig)
        intervals.append((j,cutoff(j)))
        job.append((*intervals[-1],a,b,*sig))
    payload=''.join(' '.join(map(str,r))+'\n' for r in job)
    env=dict(os.environ,CAPS=str(eps),EXT='8',SPLIT='1000')
    cp=subprocess.run([binary],env=env,text=True,input=payload,stdout=subprocess.PIPE,check=True)
    lines=[tuple(map(int,x.split())) for x in cp.stdout.splitlines()]
    checks,data=lines[:len(intervals)],lines[len(intervals):]
    assert [(j,m) for j,m,*_ in checks]==intervals
    assert all(nodes>0 and edges>=3 and radial>=0 for _,_,nodes,edges,radial in checks)
    print("Polygons",sum(r[2] for r in checks),"record groups",len(data),flush=True)
    return data

def schur(data,q,c,low,eps):
    # Outward rounding is applied to each complete squared entry.
    squares=defaultdict(int)
    for i,j,k,sector,v in data:
        assert 0<=j<=i and 1<=k<=40 and v>0
        squares[i,j]+=v*k**q
        squares[j,i]+=v*k**q
    scale=10**18
    denominator=10**25*40**q
    A=defaultdict(dict)
    for (i,j),a in squares.items():
        A[i][j]=isqrt(a*scale**2//denominator)+1
    # Perron iteration only selects weights. Exact row sums certify the bound.
    v={i:scale for i in A}
    def apply():
        return {i:sum(z*v[j] for j,z in row.items()) for i,row in A.items()}
    for k in range(48):
        w=apply()
        l=max(w.values())
        v={i:(3*w[i]*scale//l+v[i])//4+1 for i in v}
    norm=max(F(x,scale*v[i]) for i,x in apply().items())
    # gain=eps*(1-c*(norm/low)**(2/q)), round down in units of 1e-9.
    left,right=0,eps
    target=c**q*(norm/low)**2
    while left+1<right:
        mid=(left+right)//2
        if F(eps-mid,eps)**q>target:left=mid
        else:right=mid
    return left,norm

def power_bound(data,low,eps,gain):
    """Check (3) independently by the row sums of a 64th matrix power."""
    square=defaultdict(int)
    for i,j,score,sector,weight in data:
        square[i,j]+=weight*score**6
        square[j,i]+=weight*score**6
    S=10**15
    entries=[(i,j,1+isqrt(x*S*S//(40**6*10**25))) for (i,j),x in square.items()]
    n=1+max(i for i,j,z in entries)
    vector=[1]*n
    for _ in range(64):
        product=[0]*n
        for i,j,z in entries:
            product[i]+=z*vector[j]
        vector=product
    threshold=low*(F(eps-gain,eps)*F(1000,2253))**3
    assert max(vector)<(S*threshold)**64

def verify(binary):
    first = old.prices[0].copy()
    first[2]=[54*old.den//100,61*old.den//100]
    old.state_tests([first],L-1,allrows=False)
    left=610000000
    names=set()
    for name,original in ref.rows():
        row=original.copy()
        if name in margin_adjustments:
            names.add(name)
            lo,hi,rebate,eps,gain=margin_adjustments[name]
            row[2]=[lo,hi]
            B,o=original[3]
            row[3]=(B-gain,o-rebate)
            if binary:
                data=residual(original,eps,binary)
                certified,norm=schur(data,6,F(2253,1000),F(lo,ref.ws.den),eps)
                print(name,"Schur bound in 1e-12 units",int(norm*10**12)+1,
                      "gain in 1e-9 units",certified,flush=True)
                assert certified>=gain
                power_bound(data,F(lo,ref.ws.den),eps,gain)
        if name=="last564":
            row[2]=[1044000000,1130000000]
        count,margins=ref.ws.states(row,L)
        lo,hi=row[2]
        assert lo==left<hi
        left=hi
        print(name,lo,hi,count,*[int(z*10**9) for z in margins],flush=True)
    assert names==set(margin_adjustments) and left==ref.ws.den*L
    print("All updated checks passed" if binary else "Only discrete checks run",L/2)

if __name__=="__main__":
    assert len(sys.argv)==2
    verify(None if sys.argv[1]=="--states" else sys.argv[1])
