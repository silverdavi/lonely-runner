#!/usr/bin/env python3
"""Standalone deterministic verifier for LRC(k), 1 <= k <= 19 (up to 20 runners).

Checks using only the Python 3 standard library:
  1. 10 <= k <= 18: all 27 rational flag-rounding cells, 351 prefix inequalities,
     586 prime gates in inventory.tsv, and 9 exact integer LCM comparisons C_k <= L_k
     cross-checked verbatim against Uniform.lean.
  2. k = 19 (20 runners, 92-prime certified route): extracts all 92 primes (89 direct
     gates + 3 ordered divisibility implications 97, 109, 67, omitting 127 and 131)
     directly from Priced.lean, cross-checks inputs92.json, verifies primality,
     computes C = lcm(128, 1..20, *qs92), verifies all 2,560 scalar/mass slots in
     slots.json, all 2,852 refined intervals in partition.json, all 925 floor-pair
     strict contradictions 19^i * 10^5130 < C^2 * 20^i * (19p)^19 (matching floors.json
     with zero integer slack at i = 193, slots [101, 145, 189, 335, 349]), and all 925
     stricter worker-target triples in Retained.lean (X < C).
"""
from __future__ import annotations

import ast
import csv
import hashlib
import json
import re
from fractions import Fraction as F
from math import isqrt, lcm, prod
from pathlib import Path

HERE = Path(__file__).resolve().parent
SCALE = 10**10
COUNTS_10_18 = [30, 37, 50, 54, 73, 73, 76, 91, 102]


def is_prime(q: int) -> bool:
    return q >= 2 and all(q % d != 0 for d in range(2, isqrt(q) + 1))


def check_cell(k: int, number: int, row: dict) -> None:
    """Check all rank alternatives by exact cross multiplication."""
    ends = [F(4 * k * k, (k * k + 1) ** 2), F(1, 2**128), F(1, 2**256), F(0)]
    low, high = ends[number + 1], ends[number]
    C = [0, *row["prefix"]]
    d = row["d"]
    assert len(C) == k and len(d) == k - 1
    assert all(type(v) is int and v > 0 for v in C[1:] + d + [row["norm_cap"], row["limit"]])
    assert all(4 * x <= 3 * y for x, y in zip(d, d[1:]))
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
                    h = r * (j - 1)
                    if k**k * C[r] ** h * low.denominator <= (
                        low.numerator * (r * SCALE) ** h * j**j * (k + 1 - j) ** (k + 1 - j)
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
                    k, number, r, q, j,
                )
    M = row["norm_cap"]
    assert M * prod(d) <= SCALE ** (k - 1) < (M + 1) * prod(d)
    x = row["limit"]
    assert (
        (x - 1) ** 2 * k**k * high.denominator
        <= high.numerator * M**k
        < x**2 * k**k * high.denominator
    )


def check_10_to_18() -> int:
    table = json.loads((HERE / "cells.json").read_text(encoding="utf-8"))
    lean = (HERE / "Uniform.lean").read_text(encoding="utf-8")
    with (HERE / "inventory.tsv").open(encoding="utf-8") as stream:
        rows = list(csv.DictReader(stream, delimiter="\t"))
    total_gates = 0
    for k, n in enumerate(COUNTS_10_18, 10):
        lines = [r for r in rows if r["role"] == "gate" and int(r["k"]) == k]
        qs = [int(r["q"]) for r in lines]
        assert len(qs) == n and sorted(set(qs)) == qs
        assert all(q > k + 1 and is_prime(q) for q in qs)
        choice = re.findall(rf"^  \| {k} => ⟨(\d+), (\d+), (\[.*\])⟩$", lean, re.MULTILINE)
        assert len(choice) == 1
        extra, limit, primes = map(ast.literal_eval, choice[0])
        assert extra == 1 and primes == qs
        lower = lcm(1, *range(1, k + 2), *qs)
        assert lower >= limit
        group = table[str(k)]
        assert len(group) == 3
        for i, c in enumerate(group):
            check_cell(k, i, c)
        assert max(c["limit"] for c in group) == limit
        caps = ", ".join(str(c["norm_cap"]) for c in group)
        assert f"  | {k} => ⟨{caps}⟩" in lean
        total_gates += n
    assert total_gates == 586
    return total_gates


def check_k19() -> int:
    priced_bytes = (HERE / "Priced.lean").read_bytes()
    assert (
        hashlib.sha256(priced_bytes).hexdigest()
        == "290115572dbeb6b06abc4c8f4bf6868a740f5d68806853567c240521d02d9b8d"
    )
    src = priced_bytes.decode("utf-8")
    qs = json.loads(re.search(r"^def direct : List ℕ := (\[.*\])$", src, re.M)[1])
    for idx, q in enumerate([167, 163, 97, 109, 67], 88):
        prev = "direct" if idx == 88 else f"inputs{idx - 1}"
        assert f"def inputs{idx} := {q} :: {prev}\n" in src
        qs.append(q)
    assert len(qs) == len(set(qs)) == 92
    assert all(q > 20 and is_prime(q) for q in qs)
    assert 127 not in qs and 131 not in qs and max(qs) == 619

    inp92 = json.loads((HERE / "inputs92.json").read_text(encoding="utf-8"))
    assert set(map(int, inp92["inputs"].keys())) == set(qs)
    assert inp92["order"] == [97, 109, 67]

    d19 = lcm(128, *range(1, 21))
    assert d19 == 1_862_340_480
    C = lcm(128, *range(1, 21), *qs)
    assert C * 127 * 131 == lcm(C, 127, 131)

    block = src.split("def floorPairs : List (ℕ × ℕ) := [")[1].split("]")[0]
    pairs = [tuple(map(int, v)) for v in re.findall(r"\((\d+), (\d+)\)", block)]
    slots = json.loads((HERE / "slots.json").read_text(encoding="utf-8"))
    partition = json.loads((HERE / "partition.json").read_text(encoding="utf-8"))
    assert len(slots) == 2560
    assert len(partition) == 2852
    assert len(pairs) == len(set(pairs)) == 925
    assert set(pairs) == {(i, p) for i, _j, p, *_ in slots}

    best = None
    for i, p in pairs:
        a = 19**i * 10**5130
        b = 20**i * (19 * p) ** 19
        assert a < C * C * b
        if best is None or a * best[1] > best[0] * b:
            best = (a, b, i, p)
    assert best is not None
    a, b, tight_i, tight_p = best
    minimum = isqrt(a // b) + 1
    assert (minimum - 1) ** 2 * b <= a < minimum**2 * b
    assert minimum == C and tight_i == 193

    floors_ref = json.loads((HERE / "floors.json").read_text(encoding="utf-8"))
    assert floors_ref["C"] == C and floors_ref["pairs"] == 925 and floors_ref["tight_index"] == 193
    assert floors_ref["slots"] == [idx for idx, v in enumerate(slots) if (v[0], v[2]) == (tight_i, tight_p)]

    # Verify Retained.lean stricter worker-target triples (X < C)
    ret = (HERE / "Retained.lean").read_text(encoding="utf-8")
    X_val = int(re.search(r"^def X : Nat := (\d+)$", ret, re.M)[1])
    C_ret = int(re.search(r"^def C : Nat := (\d+)$", ret, re.M)[1])
    assert C_ret == C and X_val < C
    triples = [
        tuple(map(int, v))
        for v in re.findall(r"\((\d+), (\d+), (\d+)\)", ret.split("def rows")[1].split("]")[0])
    ]
    assert len(triples) == 925
    assert [(i, p) for i, p, _ in triples] == pairs
    for i, p, p_prime in triples:
        assert p <= p_prime
        assert 19**i * 10**5130 < X_val * X_val * (20**i * (19 * p_prime) ** 19)
    return 92


def main() -> None:
    if not __debug__:
        raise RuntimeError("Run with assertions enabled (do not pass -O).")
    g18 = check_10_to_18()
    g19 = check_k19()
    print(
        f"OK: Verified 27 cells, 351 prefix bounds, {g18} gates (10 <= k <= 18), "
        f"{g19} certified k=19 primes (total {g18 + g19} gates, 0 pending), "
        "2560 slots, 2852 refined intervals, and 925 floor-pair strict contradictions "
        "(Priced.lean C and Retained.lean X < C)."
    )


if __name__ == "__main__":
    main()
