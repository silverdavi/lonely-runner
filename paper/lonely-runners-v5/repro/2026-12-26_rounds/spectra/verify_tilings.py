"""Independent exact audit of the higher-layer rate census, Python 3.10+.

Enumerate primitive nondecreasing rate lists first. For each, solve for
pairwise disjoint cyclic placements by modular separation of starting times.
This does not import the original search or assume its tiling witnesses.
"""
from collections import Counter
from functools import cache
from math import gcd, lcm
from pathlib import Path


def candidates(n):
    maximum = lcm(*range(1, n))
    rates = [i for i in range(1, maximum + 1) if maximum % i == 0]

    def extend(prefix, choices):
        if len(prefix) == n:
            if gcd(*prefix) == 1:
                yield prefix
            return
        for i in choices:
            following = [j for j in choices if i <= j and i+j <= n*gcd(i,j)]
            yield from extend(prefix+(i,), following)

    yield from extend((), rates)


@cache
def allowed(n, common, i, s, j):
    """Starts of a j-row which avoid all interior overlaps with row (i,s)."""
    w, v = common//i, common//j
    period = gcd(n*w, n*v)
    return sum(1 << t for t in range(n*v) if w <= (t-s) % period <= period-v)


def solvable(rates):
    n, common = len(rates), lcm(*rates)
    counts = Counter(rates)
    domains = {i: (1 << (n*common//i)) - 1 for i in counts}
    # Treat the fastest anchor separately. Other copies keep their full domain.
    root = max(rates)
    counts[root] -= 1

    def search(i, s, domains):
        nxt = {}
        for j, dom in domains.items():
            if not counts[j]:
                continue
            new = dom & allowed(n, common, i, s, j)
            if j == i:
                new &= -(1 << (s+1))
            if new.bit_count() < counts[j]:
                return False
            nxt[j] = new
        if not nxt:
            return True
        j = min(nxt, key=lambda k: nxt[k].bit_count())
        counts[j] -= 1
        bits = nxt[j]
        while bits:
            mask = bits & -bits
            bits -= mask
            if search(j, mask.bit_length()-1, nxt):
                return True
        counts[j] += 1
        return False

    return search(root, 0, domains)


def main():
    text = []
    for n in range(3,11):
        lists = list(candidates(n))
        found = [row for row in lists if solvable(row)]
        print(f"d={n-1} lists={len(lists)} tilings={len(found)}", flush=True)
        text.append(f"d={n-1} types={len(found)}")
        text.extend("  " + " ".join(map(str, row)) for row in found)
        allowed.cache_clear()
    src = Path(__file__).resolve().parents[2] / "2026-12-26_push/spectra/tilings.txt"
    if text != src.read_text().splitlines():
        raise RuntimeError("Census differs from tilings.txt")
    print("All eight lists agree exactly.")


if __name__ == "__main__":
    main()
