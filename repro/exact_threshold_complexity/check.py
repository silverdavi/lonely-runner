"""Exact finite checks for the shifted threshold proof draft. Python 3.10+."""
from fractions import Fraction as F
from itertools import combinations, product
from math import gcd
from random import Random

def norm(x):
    return min(x % 1, (-x) % 1)

def cover(N, scales):
    rows = {v:F(0) for v in range(2,2*N+1,2)}
    for c in scales:
        assert gcd(c, 6)==1 and 96*c<=N
        for v in (8,32,192):
            assert rows.pop(c*v)==0
        for v in (12,24,48,96):
            assert rows[c*v]==0
            rows[c*v]=F(N+1,2*N)
        for v in (16,64):
            assert rows[c*v]==0
            rows[c*v]=-F(1,N)
        for v in (3,9):
            assert c*v not in rows
            rows[c*v]=F(1,4)
    assert len(rows)==N-len(scales)
    return sorted(rows.items())

def critical(N, scales):
    rows=cover(N,scales)
    d=F(1,N)
    rows=rows[1:]+rows[:1]
    cuts=[]
    for i,(v,s) in enumerate(rows):
        for a in range(-1,v+3):
            l=(a-s-d)/v
            r=(a-s+d)/v
            if r>=0 and l<=1:
                cuts.append((l,r,i))
    cuts.sort()
    def witness(n):
        end=F(-1)
        for l,r,i in cuts:
            if i>=n:
                continue
            if l>=end:
                if end<0 and l>=0:
                    return F(0)
                if end>=0:
                    return (end+l)/2
            if r>end:
                end=r
            if end>1:
                return None
        return F(1)
    lo,hi=0,len(rows)
    assert witness(hi) is None
    while hi>lo+1:
        m=(lo+hi)//2
        if witness(m) is None:
            hi=m
        else:
            lo=m
    x=F(3,8*N)
    b,s=rows[lo]
    assert lo+1==len(rows) and b==2 and s==0
    assert all(norm(v*x+p)>=F(3,2*N) for v,p in rows[:lo])
    assert norm(b*x+s)<d
    print("cover", N, len(rows), "intervals",len(cuts),"critical",lo,"pivot",b)
    return rows[:lo],b,s,x

def crt_test(N, scales):
    P,b,s,x=critical(N,scales)
    d=F(1,N)
    p,q=[r for r in (3,5,7,11,13) if b%r][:2]
    L=p*q
    assert 2*L<N
    n=round(b*x+s)
    count=0
    for Q in (p,q,L):
        for h in range(1,Q):
            if gcd(h,Q)!=1:
                continue
            w=b*L*h//Q
            assert w%L
            for a in range(Q):
                phase=h*(s-a)/Q
                for m in range(Q):
                    t=(m+x)/L
                    hit=norm(w*t+phase)
                    assert hit!=d
                    assert (hit<d)==((b*m+n)%Q==a)
                    count+=1
    # The four tuples on the two surviving Boolean domains.
    for allowed in range(16):
        bad=[(Q,a) for Q in (p,q) for a in range(2,Q)]
        bad.extend((L,a) for a in range(L) if a%p<2 and a%q<2 and
                   not ((allowed>>(2*(a%p)+a%q))&1))
        inp=[]
        for Q in (p,q,L):
            units=(h for h in range(1,Q) if gcd(h,Q)==1)
            for mod,a in bad:
                if mod==Q:
                    h=next(units)
                    inp.append((b*L*h//Q,h*(s-a)/Q))
        assert len(set(v for v,_ in inp))==len(inp)
        assert any(all(norm(v*(m+x)/L+a)>d for v,a in inp)
                   for m in range(L))==bool(allowed)
    # At the small host sizes this exercises the lifted constraints separately.
    # For an actual full-count instance use one unary exclusion, then pad.
    a=1
    s1=(s-a)/p
    aug=[(p*v,t) for v,t in P]+[(b,s1)]
    m=next(m for m in range(p) if (b*m+n)%p!=a)
    u=(m+x)/p
    assert all(norm(v*u+t)>d for v,t in aug)
    q=next(j for j in range(N//4+1,N//2) if all(j%i for i in range(2,j)))
    pads=[]
    m=0
    rng=Random(42)
    left=N-1-len(aug)
    for i in range(1,6):
        level=[(h,F(rng.randrange(997),997)) for h in range(1,min(q,left+1))]
        m=next(m+digit*q**(i-1) for digit in range(q)
               if all(norm(h*(m+digit*q**(i-1)+u)/q**i+r)>d for h,r in level))
        pads.extend((h*q**(5-i),r) for h,r in level)
        left-=len(level)
    inst=[(v*q**5,r) for v,r in aug]+pads
    assert len(inst)==len(set(v for v,_ in inst))==N-1
    assert all(norm(v*(m+u)/q**5+r)>d for v,r in inst)
    print("exact residue tests",count,"tuple subsets",16,"final count",len(inst))

def check_balance():
    for d in range(2,101):
        H=2*d*(d+1)
        ok={(i,j,k) for i in range(d+2) for j in range(d+1) for k in range(3)
            if i*d+j*(d+1)+k*H==H+H//2}
        assert ok=={(d+1,0,1),(0,d,1)}
    print("weighted sign solutions",99,"values of d")

def main_check():
    # Root indices 0,1 are selectors, 2+2*i and 3+2*i are u_i and x_i.
    def branch_clauses(valid, choices):
        clauses=[]
        for j,(a,b) in enumerate(product((0,1),repeat=2)):
            g=[(0,1-a),(1,1-b)]
            u,x=2+2*j,3+2*j
            clauses.extend([g+[(u,1),(x,1)],g+[(u,0 if valid else 1),(x,0)],
                            g+[(u,choices[j])]])
        return clauses
    tests=0
    for valid in [True,False]:
        for choices in product((0,1),repeat=4):
            cs=branch_clauses(valid,choices)
            def good(bits):
                return all(any(bits[v]==b for v,b in c) for c in cs)
            sat=[bits for bits in product((0,1),repeat=10) if good(bits)]
            assert bool(sat)==(valid or any(choices))
            if valid:
                for c in cs:
                    for i,(v,b) in enumerate(c):
                        # Force the tested root sign and choose a different
                        # untested occurrence to satisfy this main clause.
                        assert any(bits[v]==b and any(bits[w]==t
                           for k,(w,t) in enumerate(c) if k!=i) for bits in sat)
                        tests+=1
                for v in range(10):
                    assert {bits[v] for bits in sat}=={0,1}
    print("one-test guard checks",tests,"free-sign assignments",32)

def three_sat():
    # Eight clauses forbidding all Boolean triples. Remove one to get a yes input.
    # The only use of the general proof in this test is the cover bound of §2.
    scales=[c for c in range(1,51) if gcd(c,6)==1][:17]
    N=96*max(scales)
    d=F(1,N)
    eta=F(1,16*N*N)
    grid=64*N*N
    P=cover(N,scales)[1:]
    L=3*5*7
    x=F(3,8*N)
    assert all(norm(v*x+p)>=d+eta for v,p in P)
    blocks=[(Q,a) for Q in (3,5,7) for a in range(2,Q)]
    clauses=[a for a in range(L) if all(a%q<2 for q in (3,5,7))]
    assert len(clauses)==8
    for omit in (None,*clauses):
        exc=blocks+[(L,a) for a in clauses if a!=omit]
        rows=[(L*v,r) for v,r in P]
        for Q in (3,5,7,L):
            units=(h for h in range(1,Q) if gcd(h,Q)==1)
            for mod,a in exc:
                if mod!=Q:continue
                h=next(units)
                rows.append((2*L*h//Q,F(-h*a,Q)))
        assert len(rows)==len(set(v for v,_ in rows))
        yes=[m for m in range(L) if all((2*m-a)%Q for Q,a in exc)]
        assert len(yes)==int(omit is not None)
        # Rounded phases differ by at most 1/(128N^2) on every row.
        rounded=[(v,F(round(r*grid),grid)) for v,r in rows]
        assert max(abs(r-s) for (_,r),(_,s) in zip(rows,rounded))<=eta/8
        if omit is None:
            assert len(rows)==N-1
            for m in range(L):
                assert any((m-a)%Q==0 for Q,a in exc)
        else:
            assert len(rows)==N-2
            # A single zero-phase pad at speed 1 suffices, after dilation by 2.
            inst=[(2*v,r) for v,r in rounded]+[(1,F(0))]
            assert len(set(v for v,_ in inst))==N-1
            t=(yes[0]+x)/L
            t=max([t/2,(1+t)/2],key=norm)
            assert all(norm(v*t+r)>=d+eta/2 for v,r in inst)
    print("3-CNF instances",9,"moving speeds",N-1,"common grid",grid)

if __name__=="__main__":
    check_balance()
    main_check()
    crt_test(96,[1])
    crt_test(480,[1,5])
    three_sat()

