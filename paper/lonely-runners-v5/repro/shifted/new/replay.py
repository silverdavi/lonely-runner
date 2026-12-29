"""Replay the incremental density via an event sweep and neighborhood dominance."""
from certificate import problem, Q, prod, BASE, PRIOR, sys, HERE
from collections import defaultdict
from scheduler import select
from functools import lru_cache
sys.setrecursionlimit(10000)

def optimum(rows):
    # Delete dominated vertices in batches with a deterministic tie-break.
    value=0
    while rows:
        by=defaultdict(int)
        for j,(_,H,_,_) in enumerate(rows):
            for h in H:by[h]|=1<<j
        edges=[]
        for _,H,_,_ in rows:
            e=0
            for h in H:e|=by[h]
            edges.append(e)
        survivors=[]
        for i,r in enumerate(rows):
            neighbors=edges[i]^(1<<i)
            if not neighbors:
                value+=r[0]
                continue
            while neighbors:
                j=(neighbors&-neighbors).bit_length()-1
                if rows[j][0]>=r[0] and edges[i]&edges[j]==edges[j] and (
                       rows[j][0]>r[0] or edges[j]!=edges[i] or j<i):
                    break
                neighbors&=neighbors-1
            else:survivors.append(r)
        if len(survivors)==len(rows):return value+select(survivors)[0]
        rows=survivors
    return value

@lru_cache(maxsize=10000)
def difference(rows):
    if not any(r[2]>=68 for r in rows):return 0
    gain=optimum(sorted(rows))-optimum(sorted(r for r in rows if r[2]<68))
    assert gain>=0
    return gain

def replay(M,result):
    J,_,R,P,_,_=problem()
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
    actual=PRIOR+delta
    if result is None:
        print('alpha',actual)
    else:
        assert actual==result
    assert actual>PRIOR
    print('M',M,'positive spans',spans+int(gain>0),'verified',float(1/actual-1),flush=True)


if __name__=='__main__':
    assert __debug__
    if sys.argv[1:]==['--deep']:
        replay(1000000,None)
        print("PASS")
        sys.exit()
    chosen={int(x) for x in sys.argv[1:]}
    tested=set()
    for l in (HERE/'certificate.txt').read_text().splitlines():
        if l.startswith('cutoff '):
            M=int(l.split()[1])
        elif l.startswith('alpha ') and (not chosen or M in chosen):
            replay(M,Q(l.split()[1]))
            tested.add(M)
    assert (chosen or {1000,10000,200000})<=tested
    print('PASS')
