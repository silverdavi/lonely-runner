"""Generate and audit the required height profiles. Integers only."""
import sys
from math import gcd
from collections import Counter

if not __debug__:
    raise RuntimeError("Assertions required")


def active(h):
    c = Counter(h)
    horizontal = c[0]**2 + sum(z*(z-1)//2 for k,z in c.items() if k)
    return horizontal != 1 and gcd(*h) == 1


def base(prefix=(), rem=31):
    if len(prefix) == 7:
        if active(prefix):
            yield prefix
        return
    for i in range(prefix[-1] if prefix else 0, rem//(7-len(prefix))+1):
        yield from base(prefix+(i,), rem-i)


def load(filename):
    obj = list()
    summary = None
    for l in open(filename):
        r = l.split()
        assert r[0] in {'done','P','H'}
        if r[0] == 'P':
            h = tuple(map(int,r[1:]))
            assert len(h) == 7 and tuple(sorted(h)) == h and 31 < sum(h) <= 81
            assert min(h) >= 0 and active(h)
            obj.append(h)
        if r[0] == 'done':
            assert summary is None
            summary = l.strip()
    assert summary == ('done all=37991251 tested=21569843 nt=145950675 '
                       'covered=21569843 failed=0 sets=8992')
    assert len(set(obj)) == len(obj) == 8992
    return set(obj)


def verify(data, expected):
    got = []
    nodes = 0
    for name in data:
        for line in open(name):
            r = line.split()
            assert r[:2] == ['P', '7'] and r[5] == '0'
            nodes += int(r[3])
            got.append(tuple(map(int, r[2].strip(',').split(','))))
    assert len(set(got)) == len(got) and set(got) == expected
    print('checked',len(got),'profiles,',nodes,'states, zero survivors')


if __name__ == '__main__':
    small = set(base())
    assert len(small) == 12994
    if sys.argv[1] == 'base':
        for h in sorted(small):
            print('P',*h)
    elif sys.argv[1] == 'check':
        high = load(sys.argv[2])
        verify(sys.argv[3:4],small)
        verify(sys.argv[4:],high)
    else:
        raise SystemExit('choose base or check')
