"""Replay the incremental density by directly testing active rule priorities."""
from proof import inputs, Q, prod, BASE, ALPHA, Path, sys, HERE
from collections import defaultdict
from scheduler import select
from functools import lru_cache
sys.setrecursionlimit(10000)

@lru_cache(maxsize=16000)
def difference(rows):
    """Profit relative to the priority policy on a union of components."""
    incumbent,used=select(r for r in rows if r[2]<31)
    seen=set(h for r in used for h in r[1])
    first={}
    for _,H,i,m in rows:
        if i>=44:continue
        for h in H:
            first[h]=min(first.get(h,(i,-m)),(i,-m))
    for w,H,i,m in rows:
        if 31<=i<44 and all(first[h]==(i,-m) for h in H):
            assert seen.isdisjoint(H)
            seen.update(H)
            incumbent+=w
    gain=select(rows)[0]-incumbent
    assert gain>=0
    return gain

def replay(M,result):
    J,_,R,_,P,_=inputs()
    W=[]
    for i,(T,g,H,E,I) in enumerate(R):
        points=sorted(h*u for h in H for u in J[:g])
        x=T
        for j,y in enumerate(points[:g]):
            if y>x:
                W.append((x,y,i,g-j,H))
                x=y
    Y=624*(M+1)
    assert min(r[0] for r in W)==624
    # Generate smooth scales in order by nondecreasing prime factors.
    def scales(m=1,j=0):
        yield m
        for k in range(j,len(P)):
            if m*P[k]>M:break
            yield from scales(m*P[k],k)
    changes=defaultdict(list)
    for m in scales():
        for a,b,i,w,H in W:
            if m*a>=Y: continue
            row=(w,tuple(m*h for h in H),i,m)
            changes[m*a].append((1,row))
            if m*b<Y:
                changes[m*b].append((-1,row))
    by=defaultdict(set)
    def affected(labels):
        pending=list(labels)
        visited=set()
        rows=set()
        while pending:
            h=pending.pop()
            if h in visited:continue
            visited.add(h)
            for row in by[h]:
                if row in rows:continue
                rows.add(row)
                pending.extend(row[1])
        return difference(frozenset(rows))
    gain=0
    total=Q()
    prev=1
    spans=0
    for x,updates in sorted(changes.items()):
        if gain:
            total+=gain*Q(x-prev,x*prev)
            spans+=1
        touch={h for _,r in updates for h in r[1]}
        gain-=affected(touch)
        for sign,row in sorted(updates):
            for h in row[1]:
                if sign<0:by[h].remove(row)
                else:
                    assert row not in by[h]
                    by[h].add(row)
        gain+=affected(touch)
        assert gain>=0
        prev=x
    total+=gain*Q(Y-prev,Y*prev)
    delta=total*BASE*prod(Q(p-1,p) for p in P)
    actual=ALPHA+delta
    assert actual==result and actual>Q(1,89)
    print('M',M,'positive spans',spans+int(gain>0),'verified',float(1/actual-1),flush=True)


if __name__=='__main__':
    assert __debug__
    chosen={int(x) for x in sys.argv[1:]}
    tested=set()
    for l in (HERE/'proof.txt').read_text().splitlines():
        if l.startswith('cutoff '):
            M=int(l.split()[1])
        elif l.startswith('alpha ') and (not chosen or M in chosen):
            replay(M,Q(l.split()[1]))
            tested.add(M)
    assert (chosen or {1000,25000,1000000})<=tested
    print('PASS')
