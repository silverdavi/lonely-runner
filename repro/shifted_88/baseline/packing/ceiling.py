"""Full optimization with all 44 shifted rules. Integer counting, rational tail."""
from pathlib import Path
from math import gcd, prod
from collections import Counter,defaultdict
from fractions import Fraction as Q
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'shifted'))
from verify import prepared, ALPHA
from previous import BASE
from independent import optimum

def generate(P,M):
    values=[1]
    for p in P:
        for v in values.copy():
            v*=p
            while v<=M:
                values.append(v)
                v*=p
    return values


def integrate(Ms,W,top=None,*,emit=None):
    changes=defaultdict(list)
    for m in Ms:
        for x,y,i,w,H in W:
            if top is not None and x*m>=top: continue
            row=w,tuple(m*h for h in H)
            changes[x*m].append((1,row))
            changes[min(top,y*m) if top is not None else y*m].append((-1,row))
    active=Counter()
    labels=defaultdict(set)
    def component(S):
        need=list(S)
        visited=set()
        rows=set()
        while need:
            h=need.pop()
            if h in visited:
                continue
            visited.add(h)
            for row in labels.get(h,()):
                rows.add(row)
                need.extend(row[1])
        return optimum(tuple(sorted(rows)))
    val=0
    jumps=[]
    for x,L in sorted(changes.items()):
        if x==top:
            jumps.append((-val,x))
            active.clear()
            val=0
            break
        affected={h for _,(_,H) in L for h in H}
        old=component(affected)
        for sign,row in L:
            if active[row]==0:
                for h in row[1]:
                    labels[h].add(row)
            active[row]+=sign
            assert active[row]>=0
            if not active[row]:
                for h in row[1]:
                    labels[h].remove(row)
                del active[row]
        delta=component(affected)-old
        if delta:
            jumps.append((delta,x))
        val+=delta
        assert val>=0
    assert not active and val==0
    print('scales',len(Ms),'windows',len(W),'boundaries',len(changes),'jumps',len(jumps),flush=True)
    if emit is not None:
        emit.extend(jumps)
    return sum(Q(d,x) for d,x in jumps)

def setup():
    J,core,R,W=prepared()
    P=sorted({p for a,b,i,w,H in W for h in H for p in range(11,152)
              if h%p==0 and all(p%j for j in range(2,p))})
    assert len(P)==28 and len(R)==44
    for a,b,i,w,H in W:
        assert w>0 and 0<a<b
        for h in H:
            assert gcd(h,210)==1
            for p in P:
                while h%p==0:
                    h//=p
            assert h==1
    return J,core,R,W,P


def main(M=120000):
    J,core,R,W,P=setup()
    print('primes',P)
    theta=prod(Q(p-1,p) for p in P)
    Ms=generate(P,M)
    tail=BASE*(1-theta*sum(Q(1,m) for m in Ms))*integrate([1],W)
    print('omitted scale upper bound',tail,flush=True)
    truncated=core+BASE*theta*integrate(Ms,W)
    ceiling=truncated+tail
    assert ceiling>=ALPHA
    print('truncation reciprocal',float(1/truncated-1))
    print('ceiling',ceiling)
    print('ceiling reciprocal',float(1/ceiling-1))
    print('relative improvement at most, percent',float(100*(ceiling-ALPHA)/ALPHA/(1-ceiling)))
    assert 1/ceiling-1>Q(88017,1000)
    print('PASS')


if __name__=='__main__':
    assert __debug__
    main()
