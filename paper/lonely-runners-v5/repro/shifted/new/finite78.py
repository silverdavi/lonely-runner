"""Replay finite 78-rule witnesses using the released 68-rule finite verifier.

Run with Python 3.11+ and assertions enabled. No asymptotic input is used.
The table lists proposed savings, not claims that these are optimal.
"""
from pathlib import Path
import sys

if not __debug__:
    raise SystemExit("Assertions must be enabled")
HERE = Path(__file__).resolve().parent
REPRO = HERE.parent
sys.path.insert(0, str(REPRO / "audit_shifted"))
import finite

# Component recursion in select() exceeds Python's default at 500 million.
sys.setrecursionlimit(10000)
TESTS = (
    (474, 6),
    (10_000, 113),
    (100_000, 1_137),
    (1_000_000, 11_372),
    (1_646_316, 18_708),
    (1_787_820, 20_322),
    (2_703_429, 30_731),
    (10_000_000, 113_712),
    (100_000_000, 1_137_207),
    (500_000_000, 5_685_996),
)


def main():
    rules = finite.allrows() + list(finite.new_rules(REPRO / "shifted" / "rules.txt"))
    assert len(rules) == 68
    old = sum(2 * len(row[3]) for row in rules)
    rules.extend(finite.new_rules(HERE / "rules.txt"))
    assert len(rules) == 78
    for rule in rules:
        finite.validate(*rule)
    # An integral first phase coefficient makes the residue check periodic
    # modulo four on each participating deleted seed.
    for _, _, _, _, phases in rules[68:]:
        assert all(a.denominator == 1 for a, b in phases.values())
    total = sum(2 * len(row[3]) for row in rules)
    assert (old, total) == (14954, 19308)
    print("rules", len(rules), "interval checks", total, "additional", total - old)
    jumps = finite.baseline()
    for n, h in TESTS:
        finite.check(n, h, jumps, rules)
    print("PASS")


if __name__ == "__main__":
    main()
