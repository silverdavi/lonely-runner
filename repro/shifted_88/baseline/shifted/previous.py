"""Replay the shifted cover bound with the standard library and exact arithmetic."""
from math import ceil, gcd
from pathlib import Path
from functools import cache
from fractions import Fraction as Q
from bisect import bisect_right

HERE = Path(__file__).resolve().parent
BASE = Q(8, 35)
D = Q(53, 35)
if not __debug__:
    raise RuntimeError("Enable Python assertions for verification.")


def lines(file):
    for line in (HERE/file).read_text().splitlines():
        if line and not line.startswith("#"):
            yield line.split("|")


def strip(x, primes):
    assert x > 0
    for p in primes:
        while x % p == 0:
            x //= p
    return x


def prove_cells(q, phase):
    for k in (1, 3):
        intervals = []
        for v, (a, b) in phase.items():
            m, rem = divmod(4*v, q)
            if rem == 0 and (m*k + a) % 4 == 0:
                intervals.append((Q(-4-b, m), Q(4-b, m)))
        right = Q(-1)
        for lo, hi in sorted(intervals):
            if lo > right:
                break
            right = max(right, hi)
        assert right >= 1, (q, k, right)


def read_patterns(extended=False, bonus=False, rounds=True):
    patterns = []
    files = ['bonus.txt'] if bonus else ['patterns.txt','new.txt']+(['newer.txt'] if extended else [])
    if rounds and (extended or bonus):
        files.append('boost.txt' if bonus else 'rounds.txt')
    for head, deleted, *installs in (row for file in files for row in lines(file)):
        if len(patterns)<51 and not bonus:
            i, parent, metadata = head.split()
        else:
            i, metadata = head.split()
        t, gain, span = map(int, metadata.split(':'))
        erase = list(map(int, deleted.split(',')))
        phases = {}
        for group in installs:
            coeff, values = group.split(':')
            a, b = map(int, coeff.split(','))
            for v in map(int, values.split(',')):
                assert v not in phases and v not in erase
                phases[v] = a, b
        assert int(i) == len(patterns)
        assert t>=96 and gain>0 and span>=1
        assert len(set(erase)) == len(erase)
        assert all(x % 4 == 0 for x in erase)
        evens = set(erase) | {v for v in phases if v%2 == 0}
        support = evens | phases.keys()
        assert all(x > 0 and x % 7**span for x in support)
        labels = {strip(x,[2,3,5,7]) for x in support}
        if bonus:
            assert (t,gain) == ((840,10),(960,11),(672,8),(756,9),(1176,13))[int(i)]
            assert labels == ({1,11,17} if int(i)==0 else {1,11})
        else:
            assert labels == {1}
        assert max(evens) <= 2*t and gain == len(evens)-len(phases)
        for q in evens:
            assert q % 4 == 0
            prove_cells(q, phases)
        if 35 <= int(i) < 51:
            _, _, parent_evens, parent_p = patterns[int(parent)]
            assert evens <= parent_evens
            assert all(parent_p.get(v) == p or (v%2 == 0 and p == (0, 0))
                       for v, p in phases.items())
        patterns.append(((t,gain,span), support, evens, phases))
    expected = (5 if rounds else 2) if bonus else (109 if rounds else 89) if extended else 61
    assert len(patterns) == expected
    return patterns


def read_layers(patterns):
    for head, listing in lines('layers.txt'):
        h, g = map(int, head.split())
        actual = 0
        phases, erasures, occupied = {}, set(), set()
        for part in listing.split():
            m, i = map(int, part.split(':'))
            (t, gain, span), support, evens, phase = patterns[i]
            assert strip(m, [3, 5]) == 1 and span == 1 and m*t <= h
            for v in support:
                w = m*v
                assert w not in occupied
                occupied.add(w)
                if v in phase:
                    phases[w] = phase[v]
                else:
                    erasures.add(w)
            actual += gain
        assert not erasures.intersection(phases)
        assert actual == g == len(erasures) - sum(v%2 for v in phases)
        yield h, g, 1


def read_packs(patterns, file='packs.txt'):
    for head, listing in lines(file):
        h, g, s = map(int, head.split())
        actual = 0
        occupied = {}
        for part in listing.split():
            m, i = map(int, part.split(':'))
            (t, gain, _), support, evens, phase = patterns[i]
            assert strip(m, [3,5,7]) == 1 and m*t <= h and s>0
            for v in support:
                w = m*v
                assert w % 7**s
                if w in occupied:
                    assert phase.get(v) == occupied[w] == (0,0)
                occupied[w] = phase.get(v)
            actual += gain
        assert actual == g and g > 0
        yield h, g, s


def jumps(menu, cutoff):
    @cache
    def best(x):
        return max([0] + [gain+best(x//7**span)
                           for t, gain, span in menu if x >= t])

    candidates = set()
    for t, _, _ in menu:
        while t <= cutoff:
            candidates.add(t)
            t *= 7
    return [t for t in sorted(candidates) for _ in range(best(t)-best(t-1))]


def density(first, cutoff):
    # For x > cutoff: jump(x) = jump(x/7) if 7 | x, and 0 otherwise.
    return BASE*sum((Q(1,t) if 7*t <= cutoff else Q(7,6*t)) for t in first)


def C(y):
    whole, rem = divmod(y, 210)
    return 48*whole + residues[rem]


residues = [sum(gcd(k, 210) == 1 for k in range(1,r+1)) for r in range(210)]
assert max(BASE*(k+1)-v for k,v in enumerate(residues)) == D


def count(n, jumps):
    return sum(C(n//u) for u in jumps[:bisect_right(jumps, n)])


# (lower budget, exclusive upper budget, index in the extra list)
WINDOWS = [(672,720,2), (756,768,3), (840,960,0), (960,1056,1), (1176,1200,4)]
CORRECTIONS = [(672,720),(756,768),(840,1056),(1176,1200)]
EXTRA = BASE*sum(Q(1,a)-Q(1,b) for a,b in CORRECTIONS)
UPPER = max(v-BASE*k for k,v in enumerate(residues))


def boosted(n, first):
    return count(n, first) + sum(C(n//a)-C(n//b) for a,b in CORRECTIONS)


def eventual(den, first, enhanced=False):
    # For h=floor(n/den) it suffices to work at N=(den+1)*h.
    weight = EXTRA if enhanced else Q(0)
    error = len(CORRECTIONS)*(D+UPPER) if enhanced else Q(0)
    saving = boosted if enhanced else count
    choices = []
    for j,u in enumerate(first, 1):
        weight += BASE/u
        slack = (den+1)*weight-1
        if slack > 0:
            choices.append((ceil((D*j+error)/slack), j))
    end, size = min(choices)
    # For general rational d>1 the first n with floor(n/d)=h
    # is ceil(d*h). A witness of size a>=h there covers every
    # block h through a, by monotonicity in the seed size.
    h, last = 1, 0
    while h < end:
        a = saving(ceil(den*h)+h, first)
        if a < h:
            last = h
        h = max(a,h)+1
    stop = ceil((last+1)*den)
    start = 1 if last == 0 else next((n for n in range(ceil(last*den),stop)
                                   if saving(n+last, first) >= last),stop)
    print(f'denom={den} prefix={size} analytic_from_h={end} last_bad_h={last} from_n={start}')
    return start


def menu_data(P):
    return ([r[0] for r in P]+list(read_layers(P))
            +list(read_packs(P))+list(read_packs(P,'repack.txt'))
            +list(read_packs(P,'stage.txt')))



def main():
    P=read_patterns(extended=True)
    bonus=read_patterns(bonus=True)
    menu=menu_data(P)
    print(f'{len(P)} ordinary patterns and {len(bonus)} exceptions, '
          f'{2*sum(len(x[2]) for x in P+bonus)} residue checks')
    layers=list(read_layers(P))
    packs=list(read_packs(P))
    old_packs=list(read_packs(P,'repack.txt'))
    additions=list(read_packs(P,'stage.txt'))
    print(f'{len(layers)+len(packs)+len(old_packs)} earlier and '
          f'{len(additions)} new scaled combinations')
    bound=max(t for t,_,_ in menu)
    assert bound==51018336
    dominant=max(g for _,g,s in menu if s==1)
    for _,g,s in menu:
        if g>dominant:
            assert any(r+dominant>=g and j+1<=s and 7*t<=bound
                       for t,r,j in menu)
    first=jumps(menu,bound)
    assert dominant==106 and first[0]==96
    print('dominant gain',dominant,'cutoff',bound,'jumps',len(first))
    # Reproduce the public reference and the successive local baselines.
    single=[p[0] for p in P]
    assert density(jumps(single[:35],67200),67200)==Q(498607,47040000)
    old=jumps(single[:61]+layers+packs,bound)
    assert density(old,bound)==Q(139852682400587,13020304500000000)
    previous=jumps(single[:89]+layers+packs+old_packs,bound)
    old_extra=BASE*(Q(1,840)-Q(1,1056))
    old_total=density(previous,bound)+old_extra
    assert old_total==Q(74340519849928979,6789847680000000000)
    assert all(bisect_right(first,u)>=k for k,u in enumerate(previous,1))

    # Every used label p*c has normalized budget N/(p*c).
    # Its range cannot overlap a different helper prime or a root window.
    values=[]
    merged=[]
    for a,b,i in WINDOWS:
        (t,g,_),support,E,I=bonus[i]
        assert t<=a<b
        if merged and merged[-1][1]==a:
            merged[-1]=(merged[-1][0],b)
        else:
            assert not merged or merged[-1][1]<a
            merged.append((a,b))
        labels=sorted({strip(v,[2,3,5,7]) for v in support})
        paid=0
        for p in labels:
            u=bisect_right(first,a//p)
            assert u==bisect_right(first,(b-1)//p)
            paid+=u
            values.append((p,Q(a,p),Q(b,p)))
            if p==1:
                continue
            assert gcd(p,210)==1
            subE=[q for q in E if strip(q,[2,3,5,7])==p]
            subI={v:h for v,h in I.items() if strip(v,[2,3,5,7])==p}
            assert len(subE)-len(subI)==u
            for q in subE:
                prove_cells(q,subI)
        assert g==paid+1
        print(f'window [{a},{b}) row {i} labels {labels} replaced {paid} by {g}')
    assert merged==CORRECTIONS
    for p,a,b in values:
        for q,c,d in values:
            assert p==q or b<=c or d<=a
    for i in (0,1,2,3):
        assert bonus[i][3][297][0] in (1,3)
        assert abs(bonus[i][3][297][1])==7
    assert bonus[4][3][275]==(3,7)

    # Each negative correction has its own compensating ordinary jump.
    # Truncations including the first twelve jumps remain monotone.
    holds=[720,768,96,1200]
    for (_,b),u in zip(CORRECTIONS,holds):
        assert u in first[:12] and b%u==0 and gcd(b//u,210)==1
    assert len(set(holds))==len(holds)==len(CORRECTIONS)

    core=density(first,bound)
    gain=core+EXTRA
    print(f'ordinary density={core}, window correction={EXTRA}')
    print(f'seed density={gain}')
    print(f'liminf E(n)/n >= {gain/(1-gain)} = 1/{float(1/gain-1):.10f}')
    assert gain==Q(49544380222162639921,4491484240320000000000)
    assert gain>Q(125,11332)>Q(3,272)>Q(1,91)>old_total
    for nrows,nextra,weight in [
        (89,0,old_extra),
        (93,0,old_extra+BASE*(Q(1,756)-Q(1,768))),
        (109,0,EXTRA), (109,11,EXTRA), (109,78,EXTRA)]:
        part=single[:nrows]+layers+packs+old_packs+additions[:nextra]
        assert any(t<=bound and g==106 and s==1 for t,g,s in part)
        for _,g,s in part:
            if g>dominant:
                assert any(r+dominant>=g and j+1<=s and 7*t<=bound
                           for t,r,j in part)
        ratio=density(jumps(part,bound),bound)+weight
        if nrows>89:
            assert ratio>Q(1,91)
        print(f'rows={nrows} new_combinations={nextra} reciprocal={float(1/ratio-1):.10f}')
    assert ratio==gain
    print('first jumps',first[:39])
    print('C discrepancy lower',-D,'upper',UPPER)
    starts=[(90,54214),(91,7217),(92,6933),(93,6886),(94,95),(95,1),
            (Q(901,10),53882),(Q(1799,20),86732),(Q(899,10),150771),
            (Q(359,4),428474),(Q(897,10),705048)]
    for d,start in starts:
        assert eventual(d,first,True)==start
    for n in [474,664,747,759,830,949,1045,1163,1496,6887,41411,10**4,10**5,10**6]:
        h=n
        while (a:=boosted(n+h,first))<h:
            h=a
        if n==10**6:
            assert h==11157
        print(f'n={n} gain>={h} circumference>={n+h+1}')
    print('PASS')


if __name__=='__main__':
    main()
