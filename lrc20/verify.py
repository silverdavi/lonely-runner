"""Independent certificate reader. No imports from the producer or external ledgers."""

import ast
import csv
import gzip
import json
import re
from fractions import Fraction as F
from hashlib import sha256
from itertools import pairwise
from math import isqrt, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**10
COUNTS = [30, 37, 50, 54, 73, 73, 76, 91, 102, 94]


def check_cell(k, number, row):
    """Check all rank alternatives by cross multiplication, without optimizing."""
    ends = [F(4 * k * k, (k * k + 1) ** 2), F(1, 2**128), F(1, 2**256), F(0)]
    low, high = ends[number + 1], ends[number]
    C = [0, *row["prefix"]]
    d = row["d"]
    assert len(C) == k and len(d) == k - 1
    assert all(
        type(v) is int and v > 0 for v in C[1:] + d + [row["norm_cap"], row["limit"]]
    )
    assert all(4 * x <= 3 * y for x, y in pairwise(d))
    N = k + 1
    for r in range(1, k):
        assert sum(d[:r]) <= C[r]
        target = F(C[r], SCALE)
        assert target <= F((N - 2) ** 2, N * N)
        for q in range(1, r + 2):
            for j in range(q, k - (r + 1 - q) + 1):
                if j == q == 1:
                    continue
                if q == 1:
                    # Either volume alone works, or rounding must pay the full price.
                    h = r * (j - 1)
                    if k**k * C[r] ** h * low.denominator <= (
                        low.numerator
                        * (r * SCALE) ** h
                        * j**j
                        * (k + 1 - j) ** (k + 1 - j)
                    ):
                        continue
                    a = max(
                        F(max(0, N - 2 * j) ** 2, N * N * j),
                        F(8 * (k - j) ** 2, ((j + 1) * N) ** 2),
                    )
                else:
                    u = F((N * q - 2 * j) ** 2, j * N**2)
                    if min(q, r) * target <= u:
                        continue
                    a = u / q
                if target <= a:
                    continue
                h = k - r + q - j
                b = F(max(N - 2 * h, 0) ** 2, (N * h) ** 2)
                assert b > a and q < r, (k, number, r, q, j)
                assert (target - a) * b * 4**q * SCALE <= (b - a) * 3**q * C[r - q], (
                    k,
                    number,
                    r,
                    q,
                    j,
                )
    M = row["norm_cap"]
    assert M * prod(d) <= SCALE ** (k - 1) < (M + 1) * prod(d)
    x = row["limit"]
    assert (
        (x - 1) ** 2 * k**k * high.denominator
        <= high.numerator * M**k
        < x**2 * k**k * high.denominator
    )


def extreme19():
    """Three exact AM–GM tests for the scalar at the top of the window."""
    rho, ratio = F(1, 20), F(21, 19)
    t = [F(39, 20) / ratio**n for n in range(6)]
    bottom, top = F(0), (1 - rho) ** 95
    for upper, times in (
        (rho / t[5], []),
        (F(1, 21), t[:3] + [t[5]]),
        (F(1, 19), t[:3] + [(1 + rho) * ratio, 1 + rho]),
    ):
        assert bottom < upper
        assert all(1 + rho <= x <= 2 - rho and bottom * x >= rho for x in times)
        assert all(x >= ratio * y for x, y in pairwise(times))
        low = [upper, *[(1 + rho) / x for x in times[:3]]]
        high = [F(1), *[(1 - rho) / x for x in times[3:]]]
        mean = sum(x * x for x in low + high) / len(low + high)
        assert max(low) ** 2 <= mean <= min(high) ** 2
        assert prod(x * x / mean for x in low + high) < top
        bottom = upper
    assert bottom == F(1, 19)


def check_window(data, limit):
    """Cover and integer ceiling given the archived geometric product floors."""
    extreme19()
    assert data["goal"] == limit
    cells = data["cells"]
    assert len(cells) == 1423
    events = {}
    caps = []

    def visit(tree, bounds, group=None, left=0, right=SCALE):
        if "at" in tree:
            assert "p" not in tree
            m, x = tree["at"]
            assert type(m) is int and type(x) is int
            assert 2 <= m <= 18 and group in (None, m) and left < x < right
            lower, upper = tree["parts"]
            visit(lower, bounds, m, left, x)
            visit(upper, bounds, m, x, right)
        else:
            p = tree["p"]
            assert type(p) is int and p > 0 and "parts" not in tree
            num, den = bounds
            caps.append(isqrt(num // (den * (19 * p) ** 19)))

    for idx, c in enumerate(cells):
        i, j, lo, hi = (c[a] for a in ("i", "j", "L", "U"))
        assert all(type(x) is int for x in (i, j, lo, hi))
        assert 95 <= i < j <= 9600 and 0 <= lo and (hi == 0 or hi > lo)
        for a in (i, j):
            events.setdefault(a, set()).add(idx)
        visit(c["x"], (19**i * 10**5130, 20**i))
    assert min(events) == 95 and max(events) == 9600
    active = set()
    for x in sorted(events):
        active ^= events[x]
        if x == 9600:
            assert not active
            break
        spans = sorted((cells[a]["L"], cells[a]["U"]) for a in active)
        assert spans and spans[0][0] == spans[-1][1] == 0
        assert all(u == l and u > 0 for (_, u), (l, _) in pairwise(spans))
    assert len(caps) == 2457 and max(caps) + 1 == limit


def check():
    table = json.loads((HERE / "cells.json").read_text())
    lean = (HERE / "Uniform.lean").read_text()
    with (HERE / "inventory.tsv").open() as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    assert len(rows) == 750 and sum(v["role"] == "historical" for v in rows) == 70
    assert sum(v["role"] == "gate" for v in rows) == 680
    for k, n in enumerate(COUNTS, 10):
        lines = [r for r in rows if r["role"] == "gate" and int(r["k"]) == k]
        qs = [int(r["q"]) for r in lines]
        assert len(qs) == n and sorted(set(qs)) == qs
        assert all(q > k + 1 and all(q % i for i in range(2, isqrt(q) + 1)) for q in qs)
        choice = re.findall(
            rf"^  \| {k} => ⟨(\d+), (\d+), (\[.*\])⟩$", lean, re.MULTILINE
        )
        assert len(choice) == 1
        extra, limit, primes = map(ast.literal_eval, choice[0])
        assert extra == (1 if k < 19 else 128) and primes == qs
        lower = lcm(extra, *range(1, k + 2), *qs)
        assert lower >= limit
        if k == 19:
            w = json.loads((HERE / "window19.json").read_text())
            assert limit == w["limit"] and w["supply"] == lower
            raw = gzip.decompress((HERE / "window45.json.gz").read_bytes())
            assert sha256(raw).hexdigest() == w["window_sha256"]
            assert w["leaves"] == 2457
            check_window(json.loads(raw), limit)
            ix = (HERE / "index19.json").read_bytes()
            assert sha256(ix).hexdigest() == w["index_sha256"]
            snap = json.loads(ix)
            assert w["route_sha256"] == snap["route"] and set(
                map(int, snap["gates"])
            ) == set(qs)
            for v in lines:
                item = snap["gates"][v["q"]]
                assert v["route"] == item["route"] and v["reference"] == item.get(
                    "sha", ""
                )
                assert v["status"] == ("indexed" if "sha" in item else "pending")
            continue
        group = table[str(k)]
        assert len(group) == 3
        for i, c in enumerate(group):
            check_cell(k, i, c)
        assert max(c["limit"] for c in group) == limit
        caps = ", ".join(str(c["norm_cap"]) for c in group)
        assert f"  | {k} => ⟨{caps}⟩" in lean
    print(
        "Verified 27 cells, 351 prefix bounds, 1423 rectangles, 2457 leaf ceilings, 10 exact LCM comparisons and 680 gate identities."
    )
    print(
        "This verifies arithmetic. Gate proofs and the geometric hypotheses are separate inputs."
    )


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("assertions required")
    check()
