"""Uniform n cutoff via 9-prime optimization and a direct interval count."""
from proof import inputs,generate,integrate,Q,BASE,strip,sieve,intervals
from scheduler import PRIMES
from previous import UPPER,residues
from math import ceil
from collections import Counter

def coefficients():
    J,_,R,_,_,_=inputs()
    perm=list(range(31))+list(range(44,len(R)))+list(range(31,44))
    P=PRIMES
    V=intervals([R[i]for i in perm],J)
    start=len(R)-13
    Z=[row for row in V if row[2]>=start or all(strip(d,P)==1 for d in row[-1])]
    K=[row for row in Z if row[2]<start]
    pieces=sieve(Z,start)
    jumps=[]
    integrate(generate(P,350000),K,emit=jumps)
    W=Counter({v:d for d,v in jumps})
    assert len(W)==len(jumps)
    for p in P:
        for v,d in list(W.items()):W[v*p]-=d
        W=Counter({v:d for v,d in W.items()if d})
    W.update(J)
    for x,y,i,ban in pieces:
        W[x]+=1
        W[y]-=1
        for p in ban:
            W[p*x]-=1
            W[p*y]+=1
    print('windows',len(K),'late pieces',len(pieces),'ordinary jumps',len(J))
    return sorted((v,d)for v,d in W.items()if d)

def run():
    data=coefficients()
    Z=30000000
    weights=[(v,d)for v,d in data if v<=Z]
    loss=Q()
    balance=0
    for v,d in data:
        if v<=Z:continue
        balance+=d
        if balance<0:
            loss-=Q(balance,v)
            balance=0
    a=BASE*sum(Q(d,v)for v,d in weights)-loss
    assert a>Q(1,89)
    assert all(max(BASE*(i+1)-c,c-BASE*i)<=UPPER for i,c in enumerate(residues))
    err=UPPER*sum(abs(d)for v,d in weights)
    H=ceil(err/(89*a-1))
    print('terms',len(data),'retained',len(weights),'reciprocal',float(1/a-1),'H',H,flush=True)
    active=[(v.numerator,v.denominator,d)for v,d in data if v<=89*H]
    def saving(N):
        assert N<=89*H
        total=0
        for x,y,d in active:
            if x>N*y:break
            u=N*y//x
            total+=d*(48*(u//210)+residues[u%210])
        return total
    h=1
    last=0
    checks=0
    while h<H:
        k=saving(89*h)
        checks+=1
        if k<h:last=h
        h=max(k,h)+1
    first=next((n for n in range(88*last,88*(last+1)) if saving(n+last)>=last),88*(last+1))
    print('checks',checks,'last gap at h',last,'n threshold',first)
    full(last)

def full(last):
    from proof import gcd,prod,count
    from itertools import accumulate
    J,_,_,_,P,V=inputs()
    cap=89*(last+1)
    a=cap//624
    jumps=[]
    integrate(generate(P,a),V,cap+1,emit=jumps)
    mod=210*prod(P)
    roots=list(accumulate((gcd(i,mod)==1 for i in range(1,a+1)),initial=0))
    def exact(N):
        assert N<=cap
        total=count(N,J)
        for d,v in jumps:
            if v>N:break
            total+=d*roots[N//v]
        return total
    h=1
    missed=0
    checks=0
    while h<=last:
        k=exact(89*h)
        checks+=1
        if k<h:missed=h
        h=max(h,k)+1
    first=next((n for n in range(88*missed,88*(missed+1)) if exact(n+missed)>=missed),88*(missed+1))
    print('full checks',checks,'last gap at h',missed,'n threshold',first)
    print('PASS')

if __name__=='__main__':
    assert __debug__
    run()
