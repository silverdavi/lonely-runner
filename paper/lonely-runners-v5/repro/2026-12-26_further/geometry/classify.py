"""Check every terminal affine family directly, over the rationals."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt

if not __debug__:
    raise RuntimeError("This checker requires assertions.")


def parse(line, k):
    header, *blocks = line.split(' R')
    marker, rank, free = header.split()
    assert marker == 'S' and int(rank) == k
    width = k * 4 + 1
    rows = [tuple(map(int, b.split())) for b in blocks]
    assert len(rows) == k + 4 and all(len(r) == width * k for r in rows)
    active = [j for j in range(1, width)
              if any(r[d*width+j] for d in range(k) for r in rows)]
    assert len(active) == int(free)
    return tuple(tuple(tuple(r[d*width+j] for j in [0] + active)
                       for d in range(k)) for r in rows)


def events(rows):
    for i, a in enumerate(rows):
        yield a
        for b in rows[:i]:
            for s in [-1, 1]:
                yield tuple(tuple(x+s*y for x, y in zip(u, v))
                            for u, v in zip(a, b))


def minor(a, b):
    """Return any identically nonzero polynomial among the 2x2 minors."""
    for i, j in combinations(range(len(a)), 2):
        u, v, w, z = a[i], b[j], a[j], b[i]
        p = u[1]*v[1] - w[1]*z[1]
        q = u[1]*v[0] + u[0]*v[1] - w[1]*z[0] - w[0]*z[1]
        r = u[0]*v[0] - w[0]*z[0]
        if p or q or r:
            return p, q, r
    return None


def roots(p, q, r):
    """All rational roots of p*x^2 + q*x + r, nonzero polynomial."""
    assert p or q or r
    if not p:
        return [Fraction(-r, q)] if q else []
    d = q*q - 4*p*r
    if d < 0 or isqrt(d)**2 != d:
        return []
    return [Fraction(-q+i*isqrt(d), 2*p) for i in (1, -1)]


def refuted(labels, x):
    counts = Counter()
    for a in labels:
        v = [y[0]*x.denominator + y[1]*x.numerator for y in a]
        g = gcd(*v)
        if not g:                         # unclean
            return True
        if next(i for i in v if i) < 0:
            g = -g
        counts[tuple(u//g for u in v)] += 1
    return list(counts.values()).count(1) >= 2           # a singleton


def solve(rows):
    k = len(rows[0])
    support = [tuple(i for i, f in enumerate(a) if any(f)) for a in rows]
    if all(support.count((i,)) >= 2 for i in range(k)):
        assert k >= 3 and len(rows) <= 2*k+1
        return 'axes'
    if len(rows[0][0]) != 2:
        assert len(rows[0][0]) == 3
        from bi import bisolve
        assert bisolve(rows)
        return 'bivariate'           # exactly one parameter
    labels = list(events(rows))
    assert len(labels) == len(rows)**2
    successes = 0
    for i, a in enumerate(labels):
        candidates = set()
        for j, b in enumerate(labels):
            if i == j:
                continue
            h = minor(a, b)
            if h is None:
                break                    # this event cannot certify genericity
            candidates.update(roots(*h))
        else:
            if not all(refuted(labels,x) for x in candidates):
                return 'candidate'
            successes += 1
            if successes == 2:
                return 'univariate'
    return 'unresolved'


if __name__ == '__main__':
    k = int(sys.argv[1])
    assert k in (3, 4)
    with open(sys.argv[2]) as data:
        stat = Counter(solve(parse(line, k)) for line in data)
    print(f'k={k} checked={sum(stat.values())} axes={stat["axes"]} '
          f'univariate={stat["univariate"]}')
    expected = {3: {'univariate': 12058, 'axes': 892, 'bivariate': 992}, 4: {'axes': 2}}
    assert stat == expected[k]
    print(stat)
