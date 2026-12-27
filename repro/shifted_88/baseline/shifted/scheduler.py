"""Exact selection of shifted blocks with several coprime labels."""
from previous import (Q,BASE,D,lines,read_patterns,strip,prove_cells,jumps,density,
                      menu_data,cache,bisect_right,ceil,count,C)
from math import prod
from collections import defaultdict,Counter
PRIMES=(11,13,17,19,23,29,31,41,43)
THIN=prod(Q(p-1,p) for p in PRIMES)
def blocks():
    data=[]
    def add(t,g,E,I):
        assert len(E)-len(I)==g
        assert all(0<v<=2*t and v%4==0 for v in E)
        assert all(v>0 and (v%2 or v in E) for v in I)
        H=tuple(sorted({strip(v,(2,3,5,7)) for v in E|I.keys()}))
        assert all(strip(v,PRIMES)==1 for v in H)
        for q in E:
            prove_cells(q,I)
        data.append((t,g,H,E,I))
    for (t,g,_),_,E,I in read_patterns(bonus=True):
        add(t,g,E,I)
    for head,deleted,*installed in lines('sharing.txt'):
        i,params=head.split()
        assert int(i)==len(data)
        t,g=map(int,params.split(':'))
        erase=list(map(int,deleted.split(',')))
        assert len(erase)==len(set(erase))
        I={}
        for item in installed:
            phase,numbers=item.split(':')
            a,b=phase.split(',')
            a,b=int(a),Q(b)
            for v in map(int,numbers.split(',')):
                assert v not in I and v not in erase
                I[v]=(a,b)
        E=set(erase)|{v for v in I if v%2==0}
        add(t,g,E,I)
    return data


def smooth(bound):
    results=[1]
    for p in PRIMES:
        for u in results.copy():
            u*=p
            while u<=bound:
                results.append(u)
                u*=p
    return sorted(results)


def intervals(rows,J):
    windows=[]
    for i,(t,g,H,_,_) in enumerate(rows):
        cuts={t}|{u*h for h in H for u in J[:g] if u*h>=t}
        tail=sorted(cuts)
        for x,y in zip(tail,tail[1:]):
            w=g-sum(bisect_right(J,x//h) for h in H)
            if w>0:
                windows.append((x,y,i,w,H))
        assert sum(bisect_right(J,tail[-1]//h) for h in H)>=g
    return windows


def connected(options):
    # Entries (score, reserved labels, row, scale).
    options=sorted(options,key=lambda e:(-e[0],e[1],e[2],e[3]))
    occ=defaultdict(int)
    for i,(_,H,_,_) in enumerate(options):
        for v in H:
            occ[v]|=1<<i
    edges=[]
    for _,H,_,_ in options:
        blocked=0
        for v in H:
            blocked|=occ[v]
        edges.append(blocked)
    @cache
    def opt(mask):
        if not mask:
            return 0,0
        # Drop dominated choices and take isolated ones immediately.
        left=mask
        most=0
        while left:
            bit=left&-left
            left^=bit
            i=bit.bit_length()-1
            adjacent=mask&edges[i]
            if adjacent==bit:
                a,b=opt(mask^bit)
                return a+options[i][0],b|bit
            others=adjacent^bit
            while others:
                z=others&-others
                j=z.bit_length()-1
                if options[j][0]>=options[i][0] and not (edges[j]&mask&~adjacent):
                    return opt(mask^bit)
                others^=z
            if adjacent.bit_count()>most:
                most=adjacent.bit_count()
                split=bit
        component=split
        frontier=split
        while frontier:
            u=frontier&-frontier
            frontier^=u
            linked=mask&edges[u.bit_length()-1]&~component
            component|=linked
            frontier|=linked
        if component!=mask:
            a,b=opt(component)
            c,d=opt(mask^component)
            return a+c,b|d
        i=split.bit_length()-1
        a,b=opt(mask&~edges[i])
        return max((a+options[i][0],b|split),opt(mask^split))
    value,bits=opt((1<<len(options))-1)
    result=[row for i,row in enumerate(options) if bits>>i&1]
    used=set()
    for _,H,_,_ in result:
        assert used.isdisjoint(H)
        used.update(H)
    assert sum(r[0]for r in result)==value
    opt.cache_clear()
    return value,result


from functools import lru_cache


@lru_cache(maxsize=20000)
def part(entries):
    return connected(entries)


def select(options):
    # Resolve each connected component separately. A sweep step usually
    # changes only one component. Cache keys include all weights and labels.
    by = defaultdict(set)
    todo = set(options)
    for row in todo:
        for h in row[1]:
            by[h].add(row)
    result = []
    total = 0
    while todo:
        stack = [todo.pop()]
        current = set()
        while stack:
            row = stack.pop()
            current.add(row)
            for h in row[1]:
                add = by[h] & todo
                todo -= add
                stack.extend(add)
        gain,rows = part(frozenset(current))
        total += gain
        result.extend(rows)
    return total,result


def events(windows,limit):
    changes=defaultdict(list)
    for m in smooth(limit):
        for a,b,i,w,H in windows:
            event=(w,tuple(h*m for h in H),i,m)
            changes[a*m].append((1,event))
            changes[b*m].append((-1,event))
    selected=set()
    last=0
    diff={}
    for x in sorted(changes):
        for sign,row in sorted(changes[x]):
            if sign==1:
                selected.add(row)
            else:
                selected.remove(row)
        gain,_=select(selected)
        if gain!=last:
            diff[x]=gain-last
            last=gain
    assert last==0 and not selected
    return diff


def correction(diff):
    return BASE*THIN*sum(Q(w,v) for v,w in diff.items())


def signed(diff,top=None):
    terms={v:w for v,w in diff.items()if top is None or v<=top}
    for p in PRIMES:
        additions=[(v*p,w)for v,w in terms.items()if top is None or v*p<=top]
        for v,w in additions:
            terms[v]=terms.get(v,0)-w
            if not terms[v]:del terms[v]
    return sorted(terms.items())


def saving(N,J,terms):
    r=count(N,J)
    for v,w in terms:
        if v>N:
            break
        r+=w*C(N//v)
    return r


