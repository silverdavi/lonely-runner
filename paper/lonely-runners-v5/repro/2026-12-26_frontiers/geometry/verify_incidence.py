"""Exact elimination on positive rational sums of surviving exterior rays."""
import sys
from math import gcd, isqrt
from itertools import combinations
from collections import Counter
from functools import reduce
from itertools import product

def equations(n,rays):
    """Coordinates ordered lexicographically by row pair."""
    ix={p:q for q,p in enumerate(combinations(range(n),2))}
    assert len(rays[0])==len(ix)
    def add(P,r,s,sign):
        for a,x in enumerate(rays):
            for b,y in enumerate(rays):
                P[tuple(sorted((a,b)))]+=sign*x[ix[r]]*y[ix[s]]
    for a,b,c,d in combinations(range(n),4):
        P=Counter()
        add(P,(a,b),(c,d),1);add(P,(a,c),(b,d),-1);add(P,(a,d),(b,c),1)
        yield {k:v for k,v in P.items() if v}

def reduce_poly(P):
    if not P:return {}
    den=reduce(gcd,P.values())
    return {m:c//den for m,c in P.items() if c}
def cancel(P,Q,x):
    m,n=P[x],Q[x]
    return reduce_poly({e:h for e in set(P)|set(Q) if (h:=n*P.get(e,0)-m*Q.get(e,0))})
def div_common(P):
    common=reduce(lambda a,b:a&b,map(Counter,P))
    if not common:return P
    return {tuple(sorted((Counter(k)-common).elements())):c for k,c in P.items()}

def failure(P):
    if not P:return False
    if all(v>0 for v in P.values()) or all(v<0 for v in P.values()):return True
    x=sorted(set(j for k in P for j in k))
    if len(x)!=2:return False
    a,b=x
    if len(next(iter(P)))==2:
        A=P.get((a,a),0);B=P.get((a,b),0);C=P.get((b,b),0)
        d=B*B-4*A*C
        if d<0 or isqrt(d)**2!=d:return True
    # A homogeneous binary polynomial admitting a nonzero rational root
    # has a projective root (possibly on an axis) modulo every prime.
    for p in [2,3,5,7,11,13,17,19,23]:
        if all(sum(v*(s**k.count(a))*(t**k.count(b)) for k,v in P.items())%p
               for s,t in [(1,0)]+[(i,1) for i in range(p)]):
            return True
    return False

def refute(n,rays,degree=2):
    q=list(equations(n,rays));piv={}
    while q:
        P=reduce_poly(q.pop())
        if not P:continue
        if failure(P):return True
        lead=max(P)
        if lead in piv:
            q.append(cancel(P,piv[lead],lead));continue
        piv[lead]=P
        for x,Q in list(piv.items()):
            if x!=lead and lead in Q:
                R=cancel(Q,P,lead);piv[x]=R
                if failure(R):return True
                R0=div_common(R)
                if R0!=R:q.append(R0)
        Q=div_common(P)
        if Q!=P:q.append(Q)
        if len(lead)<degree:
            for i in range(len(rays)):
                q.append({tuple(sorted(k+(i,))):c for k,c in P.items()})
    return False
def data(path):
    queue=[]
    for line in open(path):
        if line.startswith('S '):
            header,*rows=line.split(' R ')
            n=int(header.split()[1])
            assert len(rows)==int(header.split()[2])
            queue.append((n,tuple(sorted(tuple(map(int,r.split())) for r in rows))))
        elif line.startswith('P '):
            b=list(map(int,line.split()[1]))
            a=[j for j,c in enumerate(b) for _ in range(c)]
            active=[a[i]!=a[j] for i,j in combinations(range(len(a)),2)]
            def expand(r):
                assert len(r)==sum(active)
                t=iter(r)
                return tuple(next(t) if z else 0 for z in active)
            for n,rows in queue:
                assert n==len(a)
                yield n,tuple(expand(r) for r in rows)
            assert len(queue)==int(line.split()[3])
            queue=[]
    assert not queue

def check(n,R):
    if refute(n,R):return 'poly2'
    q=list(equations(n,R))
    for p in [2,3,5,7,11,13]:
        if p**len(R)>10**5:break
        for a in product(range(p),repeat=len(R)):
            if not any(a):continue
            if not any(sum(v*a[i]*a[j] for (i,j),v in eq.items())%p for eq in q):break
        else:return f'mod{p}'
    if len(R)==4:
        # Both residual patterns in the parallel-bundle case contain
        # z(y+z) = y*t = k*t², with k either 1 or 2. Since t>0, y=k*t.
        # Hence z/t would be a rational root of X²+kX-k.
        for k in [1,2]:
            g={(1,2):1,(1,3):-1,(2,2):1}
            h={(1,2):-3+k,(2,2):-3+k,(3,3):2}
            if g in q and h in q and 2==(3-k)*k:
                assert isqrt(k*k+4*k)**2 != k*k+4*k
                return 'quadratic'+str(k)

    raise AssertionError(('unresolved',n,R))

def profiles(n):
    """Dihedral representatives of cyclic compositions of n with ≥2 parts."""
    for mask in range(1,2**(n-1)):
        split=[0]+[i+1 for i in range(n-1) if mask>>i&1]+[n]
        w=''.join(str(j-i) for i,j in zip(split,split[1:]))
        if w!=max(t[i:]+t[:i] for t in [w,w[::-1]] for i in range(len(w))):
            continue
        if n==7 and len(w)>4 and max(w)<'3':continue
        yield w

def main(path,scope):
    targets=set(t for n in scope for t in profiles(n))
    rows=[s.split() for s in open(path) if s.startswith('P ')]
    assert len(rows)==len(targets)
    assert {p[1] for p in rows}==targets
    cones=Counter(data(path))
    stats=Counter()
    for (n,R),c in cones.items():
        stats[check(n,R)]+=c
    nodes=sum(int(p[2]) for p in rows)
    print('profiles',len(rows),'nodes',nodes,'leaves',sum(cones.values()),
          'distinct',len(cones),'refutations',dict(sorted(stats.items())))

if __name__=='__main__':
    assert __debug__
    assert len(sys.argv)==3 and sys.argv[1] in ('six','seven')
    main(sys.argv[2],range(3,7) if sys.argv[1]=='six' else [7])
