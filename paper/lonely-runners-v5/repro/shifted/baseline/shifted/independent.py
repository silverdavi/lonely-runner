"""Second optimization using branching on labels and integration over open spans."""
from collections import defaultdict
from functools import lru_cache
from math import prod, gcd
from previous import Q, BASE, menu_data, read_patterns,jumps
from scheduler import PRIMES
from latecheck import allrows
from verify import ALPHA

@lru_cache(maxsize=50000)
def optimum(rows):
    if not rows:
        return 0
    if len(rows)==1:
        return rows[0][0]
    groups = defaultdict(set)
    for row in rows:
        for label in row[1]:
            groups[label].add(row)
    # Resolve disconnected families first, then discard irrelevant labels.
    todo = set(rows)
    piece = set()
    stack = [todo.pop()]
    while stack:
        r = stack.pop()
        piece.add(r)
        for label in r[1]:
            new = groups[label] & todo
            stack.extend(new)
            todo -= new
    if todo:
        return optimum(tuple(sorted(piece)))+optimum(tuple(sorted(todo)))
    stripped = {}
    for gain,H in rows:
        reduced = tuple(z for z in H if len(groups[z])>1)
        stripped[reduced] = max(gain,stripped.get(reduced,0))
    simpler = tuple(sorted((w,H) for H,w in stripped.items()))
    if rows!=simpler:
        return optimum(simpler)
    # A one-label option may be banked unconditionally. Subtract
    # that baseline from every option taking the same label.
    payouts={H[0]:w for w,H in rows if len(H)==1}
    if payouts:
        rest=[]
        for w,H in rows:
            weight=w-sum(payouts.get(h,0) for h in H)
            if weight>0:rest.append((weight,H))
        return sum(payouts.values())+optimum(tuple(sorted(rest)))
    # A label is either free or assigned to a single option.
    p = max(groups,key=lambda k:len(groups[k]))
    free = tuple(r for r in rows if p not in r[1])
    candidate = optimum(free)
    for w,H in groups[p]:
        blocked = set(H)
        allowed = tuple(r for r in free if blocked.isdisjoint(r[1]))
        candidate = max(candidate,w+optimum(allowed))
    return candidate


def supplement(windows):
    # Use each candidate row's local budget. For every other row and pair
    # of labels, the different scale required for a hit is fixed uniquely.
    density=Q()
    for x,y,i,w,A in windows:
        if i<31:
            continue
        events={Q(x),Q(y)}
        blocked=[]
        for u,v,j,z,B in windows:
            for a in A:
                for b in B:
                    ratio=Q(a,b)
                    if (j,-ratio)>=(i,-1):
                        continue
                    left,right=u*ratio,v*ratio
                    if right<=x or left>=y:
                        continue
                    events.update([max(x,left),min(y,right)])
                    blocked.append((left,right,ratio.denominator))
        edge=sorted(events)
        for left,right in zip(edge,edge[1:]):
            m=(left+right)/2
            bad={d for a,b,d in blocked if a<m<b}
            if 1 in bad:
                continue
            divisors=set()
            for d in sorted(bad):
                if any(d%p==0 for p in divisors):
                    continue
                assert gcd(d,210)==1 and all(gcd(d,k)==1 for k in divisors)
                divisors.add(d)
            density+=w*prod(Q(p-1,p)for p in divisors)*(1/left-1/right)
    return density


def check():
    menu = menu_data(read_patterns(extended=True))
    B = max(r[0] for r in menu)
    J = jumps(menu,B)
    base = sum(Q(1,t) for t in J) + sum(Q(1,6*t) for t in J if t>B//7)
    choices = []
    windows=[]
    for i,(t,g,H,E,I) in enumerate(allrows()):
        points = sorted(u*h for h in H for u in J[:g])
        # Positive windows start at the rule's threshold and expire at
        # the g-th displaced jump. Duplicates and ties are allowed.
        x = t
        for j,y in enumerate(points[:g]):
            if x<y:
                windows.append((x,y,i,g-j,H))
                if i<31:
                    choices.append((x,y,g-j,H))
                x = y
    extra=supplement(windows)
    print("additional density",BASE*extra,flush=True)
    changes = defaultdict(list)
    def scales(start=0,m=1):
        yield m
        for i in range(start,len(PRIMES)):
            n = m*PRIMES[i]
            if n<=12500000:
                yield from scales(i,n)
    for m in scales():
        for x,y,w,H in choices:
            row = w,tuple(v*m for v in H)
            changes[x*m].append((1,row))
            changes[y*m].append((-1,row))
    active = defaultdict(int)
    offset = Q(0)
    old = last = 0
    n = 0
    by_label = defaultdict(set)
    def touched(labels):
        # Only components incident to a modified label can change score.
        pending=set(labels)
        rows=set()
        while pending:
            h=pending.pop()
            for option in by_label.get(h,()):
                if option not in rows:
                    rows.add(option)
                    pending.update(option[1])
        return optimum(tuple(sorted(rows)))
    for x in sorted(changes):
        if old:
            offset += old*(Q(1,last)-Q(1,x))
        labels={h for z,row in changes[x] for h in row[1]}
        before=touched(labels)
        for z,row in changes[x]:
            if active[row]==0:
                for h in row[1]:
                    by_label[h].add(row)
            active[row]+=z
            assert active[row]>=0
            if active[row]==0:
                del active[row]
                for h in row[1]:
                    by_label[h].remove(row)
                    if not by_label[h]:
                        del by_label[h]
        value = old-before+touched(labels)
        if value!=old:
            n+=1
        old,last = value,x
    assert not active
    thin = prod(Q(p-1,p) for p in PRIMES)
    alpha = BASE*(base+thin*offset+extra)
    assert n==24476 and alpha==ALPHA
    print('Thresholds',len(changes),'changes',n)
    print('alpha',alpha)
    print('PASS')


if __name__=='__main__':
    check()
