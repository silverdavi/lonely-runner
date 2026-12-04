#!/usr/bin/env python3
"""
Standalone exact verification of the K = 18 (19 runners) prime-sieve ledger.

Reads data/k18_primes.tsv and verifies:
  1. Exactly 102 distinct primes, strictly sorted, matching
     {31, 37, 53, 71, 73} U ({primes in [127, 733]} \\ {139, 229, 233}).
  2. Every q is prime and coprime to D18 = lcm(1..19) = 232,792,560.
  3. All 102 rows are certified (CERTIFIED or CERTIFIED-BYHAND), with valid
     64-hex SHA-256 digests for all non-pure-tree primes.
  4. In 90-digit decimal arithmetic, log(D18) + sum_{q in Q18} log(q) = 615.293767...
     exceeds B18 = 609.3 by margin 5.993767... (> 0).

Zero external dependencies (Python standard library only).
"""

from __future__ import annotations

import collections
import csv
import math
import re
import sys
from decimal import Decimal, getcontext
from pathlib import Path


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def main() -> int:
    root = Path(__file__).resolve().parent.parent
    tsv_path = root / "data" / "k18_primes.tsv"
    if not tsv_path.exists():
        print(f"ERROR: missing ledger file {tsv_path}", file=sys.stderr)
        return 1

    D18 = math.lcm(*range(1, 20))
    assert D18 == 232_792_560, f"Unexpected lcm(1..19): {D18}"

    primes: list[int] = []
    routes: collections.Counter[str] = collections.Counter()
    statuses: collections.Counter[str] = collections.Counter()

    with tsv_path.open("r", encoding="utf-8", newline="") as f:
        reader = csv.DictReader(f, delimiter="\t")
        for row in reader:
            q = int(row["q"].strip())
            log_q_col = row["log_q"].strip()
            route = row["route"].strip()
            status = row["status"].strip()
            sha = row["artifact_sha256"].strip()

            assert is_prime(q), f"{q} is not prime"
            assert math.gcd(q, D18) == 1, f"{q} is not coprime to D18={D18}"
            assert status in {"CERTIFIED", "CERTIFIED-BYHAND"}, f"Uncertified status for q={q}: {status}"
            expected_log_q = f"{math.log(q):.6f}"
            assert log_q_col == expected_log_q, f"log_q mismatch for q={q}: {log_q_col} != {expected_log_q}"
            if route == "tree-pure":
                assert sha == "pure-tree-gathered", f"Unexpected pure-tree marker for q={q}: {sha}"
            else:
                assert re.fullmatch(r"[0-9a-f]{64}", sha), f"Invalid sha256 for q={q}: {sha}"

            primes.append(q)
            routes[route] += 1
            statuses[status] += 1

    assert len(primes) == 102, f"Expected 102 primes, got {len(primes)}"
    assert primes == sorted(set(primes)), "Primes must be strictly increasing with no duplicates"

    expected_primes = [31, 37, 53, 71, 73] + [
        p for p in range(127, 734) if is_prime(p) and p not in {139, 229, 233}
    ]
    assert primes == expected_primes, "Prime list does not match Q_18 definition"

    getcontext().prec = 90
    log_D18 = Decimal(D18).ln()
    log_primes = sum(Decimal(q).ln() for q in primes)
    total = log_D18 + log_primes
    B18 = Decimal("609.3")
    margin = total - B18
    assert margin > 0, f"Ledger sum {total} does not exceed B18 = {B18}"
    assert f"{total:.6f}" == "615.293767", f"Unexpected 6-dp total: {total:.6f}"
    assert f"{margin:.6f}" == "5.993767", f"Unexpected 6-dp margin: {margin:.6f}"

    print("=== K = 18 (19 runners) Prime-Sieve Ledger Verification ===")
    print(f"D18 = lcm(1..19)           : {D18:,} (log D18 = {log_D18:.6f})")
    print(f"Primes in Q_18             : {len(primes)} / 102 (all prime, all coprime to D18)")
    print(f"Certification status       : {dict(statuses)} (102 / 102 certified)")
    print(f"Routes                     : {dict(routes)}")
    print(f"log D18 + sum log q (90dp) : {str(total)[:24]}...")
    print(f"Threshold B18              : {B18}")
    print(f"Margin (total - B18)       : +{margin:.6f} nats")
    print("RESULT: PASS")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
