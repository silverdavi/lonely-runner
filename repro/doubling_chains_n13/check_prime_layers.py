"""Exact checks of the center projections and the two finite constants."""

from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations, pairwise
from math import gcd, isqrt, lcm


def valuation(n, p):
    assert n > 0
    j = 0
    while n % p == 0:
        n //= p
        j += 1
    return j


def checks():
    c = F(1, 13)
    lo, hi = F(42, 100), F(1, 2)
    assert hi - lo > c
    assert 2 - 6 * lo - 2 * c < 0
    deltas = []
    for b in [lo, hi]:
        q = b * b + 3 * c / 4
        assert b - c > q
        y = b - c - F(1, 625)
        assert y > 0
        deltas.append(y * y - (b + c) * q)
    assert min(deltas) > F(1, 8000)
    print("Doubling, excess above 1/625, squared margins:", *deltas)
    m = F(1, 75)
    cuts = [F(0), F(39, 100), F(76, 100), F(108, 100), F(134, 100)]
    widths = [cuts[i + 1] - cuts[i] + (m / 2 if i in (0, 3) else m) for i in range(4)]
    assert F(4, 3) + F(2, 300) == cuts[-1]
    assert F(4, 3) * F(99, 100) > cuts[3] + m
    vacancy = [1 - widths[0], F(2934, 10000), F(993, 10000), F(7, 10000)]
    assert vacancy[0] == F(181, 300)
    deltas = []
    for x, y, w in zip(vacancy, vacancy[1:], widths[1:]):
        q = (w - m) ** 2 + 2 * m / 3
        assert x > q and x - m > y > 0
        deltas.append((x - m - y) ** 2 - x * q)
    assert min(deltas) > F(1, 100000)
    print("Numerator three, widths:", *widths)
    print("Surviving fractions at least:", *vacancy)
    print("Squared margins:", *deltas)

    m = F(1, 5000)
    w = F(108, 1000) + m
    assert 16 * (w - m) == 2 - F(272, 1000) == 2 - F(2, 3) * F(408, 1000)
    assert F(272, 1000) + F(408, 1000) == F(68, 100)
    q = (w - 2 * m) ** 2 + 3 * m / 4
    table = [
        89180,
        78894,
        69217,
        60150,
        51695,
        43854,
        36629,
        30022,
        24037,
        18677,
        13948,
        9856,
        6409,
        3622,
        1517,
        140,
    ]
    row = [F(z, 100000) for z in table]
    assert len(row) == 16 and row[0] == 1 - w
    for x, y in pairwise(row):
        assert x > q and x - 2 * m > y > 0 and (x - 2 * m - y) ** 2 > x * q
    print("Sixteen blocks, surviving fractions in 1/100000:", *table)


def sweep(arcs):
    """Haar integral and square integral of periodized weighted intervals."""
    changes = defaultdict(F)
    for center, radius, weight in arcs:
        length = radius * 2
        wraps = length // 1
        changes[0] += wraps * weight
        if length == wraps:
            continue
        l, r = (center - radius) % 1, (center + radius) % 1
        changes[l] += weight
        changes[r] -= weight
        if l > r:
            changes[0] += weight
    changes[1] += 0
    last = y = first = second = zero = F(0)
    for t, w in sorted(changes.items()):
        first += (t - last) * y
        second += (t - last) * y * y
        if y == 0:
            zero += t - last
        last = t
        y += w
        assert y >= 0
    return first, second, zero


def check_list(vs, p, L, a, d):
    """Enumerate every physical rational center before projection."""
    assert (
        min(vs) > 0
        and len(vs) == len(set(vs))
        and min(valuation(v, p) for v in vs) >= 1
    )
    marked = {
        v for v in vs if any(v * j % p == 0 and v * j // p in vs for j in range(1, p))
    }
    raw = defaultdict(F)
    lower = {}
    mid = F(0)
    high = []
    omitted = []
    all_arcs = []
    mask = []
    expected = {}
    for v in vs:
        e = valuation(v, p)
        u = v // p**e
        rad = F(1, L * v)
        for j in range(v):
            t = F(j, v)
            all_arcs.append((t, rad, 1))
            if v in marked and j % p == 0:
                continue
            mask.append((t, rad, 1))
            i = valuation(t.denominator, p)
            if i == 0:
                omitted.append((t, rad, 1))
                continue
            raw[i] += 2 * rad
            if i > a:
                high.append((t, rad, 1))
            elif i > a - d:
                mid += 2 * rad
            else:
                lower[t] = max(lower.get(t, 0), rad)
        for i in [e] if v in marked else range(1, e + 1):
            if i <= a - d:
                for j in range(u):
                    key = i, F(j, u)
                    expected[key] = max(expected.get(key, 0), p**a * rad)
    actual = defaultdict(F)
    for t, rad in lower.items():
        i = valuation(t.denominator, p)
        key = i, (p**a * t) % 1
        assert p**a * rad == expected[key]
        actual[key] += F(1, p**a)
    assert set(actual) == set(expected)
    assert all(w == F((p - 1) * p ** (i - 1), p**a) for (i, _), w in actual.items())
    projected = [(t, expected[i, t], w) for (i, t), w in actual.items()]
    first, second, _ = sweep(projected)
    assert first == 2 * sum(lower.values())
    b = sum(w for i, w in raw.items() if i <= a - d)
    m = max(raw.values())
    diagonal = sum(
        F((p - 1) * p ** (i - 1), p**a) * w for i, w in raw.items() if i <= a - d
    )
    assert (
        second
        <= b * b + F(p + 1, p - 1) * diagonal
        <= b * b + F(p + 1, (p - 1) * p**d) * m
    )
    vac = sweep(all_arcs)[2]
    assert vac == sweep(mask)[2]
    x = sweep(high)[2]
    tail = sweep(omitted)[0]
    assert x - mid - tail - vac <= 0 or (x - mid - tail - vac) ** 2 <= x * second
    assert sum(raw.values()) + tail == F(2 * len(vs), L) - F(2 * len(marked), p * L)
    return any(rad > F(1, 2) for _, rad, _ in projected), len(actual) < sum(
        v
        // p ** valuation(v, p)
        * (
            min(valuation(v, p), a - d)
            if v not in marked
            else int(valuation(v, p) <= a - d)
        )
        for v in vs
    )


def examples():
    stats = [0, 0, 0]
    for p in (2, 3, 5):
        base = sorted({p, 2 * p, 3 * p, p**2, 2 * p**2, p**3, p**4})
        for r in (2, 3, 4):
            for vs in combinations(base, r):
                for a, d in [(1, 0), (2, 1), (3, 1), (3, 2), (6, 1)]:
                    wraps, merged = check_list(vs, p, max(3, r + 1), a, d)
                    stats[0] += 1
                    stats[1] += int(wraps)
                    stats[2] += int(merged)
    assert min(stats) > 0
    print("Projection tests, including wraps and coincident centers:", *stats)


def population_checks():
    for p in (2, 3):
        chains = (
            ([1, 2, 4, 8], [3, 6, 12], [5, 10])
            if p == 2
            else ([4, 6, 9, 27], [10, 15, 45], [14, 21])
        )
        assert all(
            gcd(v, w) * p == w and w > v for chain in chains for v, w in pairwise(chain)
        )
        vs = {v for chain in chains for v in chain}
        for i in range(-6, 10):
            mass = F(0)
            for v in vs:
                e = valuation(v, p)
                root = not any(v * j % p == 0 and v * j // p in vs for j in range(1, p))
                if e == i or (e > i and root):
                    mass += F(1, p ** (e - i))
            assert mass <= len(chains)
    print("Layer caps checked on overlapping prime valuations and varying ratios.")


def blocked_grids():
    """A mixed primitive list where every unshifted grid through 1999 fails."""
    n = 1000
    q = 2 * n - 1
    assert all(q % i for i in range(2, isqrt(q) + 1))
    h = lcm(*range(1, q + 1))
    assert all(h % j == 0 for j in range(1, q + 1))
    v = {i * 2**j for i in range(1, 150, 2) for j in range(13)}
    assert len(v) == 975 and all(w % 157 and w % q for w in v)
    v.update(h * 2**j for j in range(24))
    k = len(v)
    chains = sum(w % 2 or w // 2 not in v for w in v)
    assert k == n - 1 and gcd(*v) == 1 and chains == 76 and chains * 13 <= k
    t = F(1, 157) + F(1, 3 * h)
    minimum = min(min(w * t % 1, (-w * t) % 1) for w in v)
    assert minimum > F(1, 158)
    print(
        "Blocked grids:",
        q,
        "speeds:",
        k,
        "chains:",
        chains,
        "multiples:",
        sum(w % q == 0 for w in v),
        "minimum > 1/158",
    )


if __name__ == "__main__":
    checks()
    population_checks()
    examples()
    blocked_grids()
