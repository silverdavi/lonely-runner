"""Independent integer replay of the finite geometry in Punctured.lean.

No third-party packages. Fails on a discrepant point, rank, split or slope.
Lean proves the implication for *all* contained cosimple lists.
"""
from ast import literal_eval
from collections import Counter
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError("Enable Python assertions")
text = Path(__file__).with_name("Punctured.lean").read_text()


def table(name):
    declaration = text.split("def " + name + " :", 1)[1]
    return literal_eval("[" + declaration.split("![", 1)[1].split("]", 1)[0] + "]")


def neg(x):
    return (-x[0], -x[1])


def sub(x, y):
    return (x[0]-y[0], x[1]-y[1])


def parallel(x, y):
    return x[0]*y[1] == x[1]*y[0]


O = (0, 0)
B = {(x, y) for x, y in product(range(-3, 4), repeat=2)
     if x*x + x*y + y*y < 9 and (x, y) not in [(1, -1), (-1, 1)]}
D = B - {O}
P = list(zip(table("c1"), table("c2")))
assert len(P) == len(B) == 29 and set(P) == B
assert [neg(x) for x in P] == P[::-1]
S = [P[i] for i in table("gpt")]
assert len(S) == 14 and set(S) == {p for p in D if p > O}
assert S[:2] == [(1, 0), (0, 1)]
weights = {abs(x+7*y) for x, y in S}
assert 0 not in weights and len(weights) == 14
triples = {tuple(sorted((x, y, sub(neg(x), y))))
           for x in D for y in D if sub(neg(x), y) in D}
through = {x: {t for t in triples if x in t} for x in D}
counts = Counter(len(through[x]) for x in S)
assert min(counts) == 5


def distinct(x, y):
    assert x != y
    if sub(x,y) in D:
        return "direct"
    for u in D:
        if sub(u,x) not in D and sub(u,y) not in D:
            continue
        for left in through[x] & through[u]:
            for right in through[y] & through[u]:
                if left != right:
                    return "anchor"
    raise AssertionError((x, y))


cert = table("certT")
assert len(cert) == len(P)
checks = Counter()
for i, (rank, j, k) in enumerate(cert):
    x, y, z = P[i], P[j], P[k]
    if rank == 0:
        assert x in {O, (1, 0), (0, 1), (-1, 0), (0, -1)}
        continue
    assert 0 <= cert[j][0] < rank and 0 <= cert[k][0] < rank
    assert tuple(sorted((y, z, neg(x)))) in triples
    for a, b in combinations([y, z, neg(x)], 2):
        checks[distinct(a, b)] += 1

multiplicity = Counter(sub(x, y) for x in B for y in B if x != y)
rare = {d for d, n in multiplicity.items() if n <= 2}
assert all(any(parallel(d, p) for p in S) for d in rare)
print("dimension 12, 14 representatives", S)
print("unordered signed zero-sum triples", len(triples))
print("triple incidence -> number of representatives", sorted(counts.items()))
print("label comparisons", sorted(checks.items()))
print("nonzero differences", len(multiplicity))
print("rare differences up to sign", sorted(d for d in rare if d > O))
print("all checks passed")
