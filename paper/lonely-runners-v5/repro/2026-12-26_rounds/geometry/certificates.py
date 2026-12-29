"""Discover the compressed Gale proof tables. This code is outside the trusted base.

Run with Python 3.12 or newer. With no arguments, compare every generated
module byte for byte with the checked-in proof tables. With --out DIR, write
a new set in a previously nonexistent directory.

Each bitmask is an unordered support of rows. An event has one bit for
a row parallel to the direction or two for a pair of equal absolute
projections. A proved clause m forbids selecting all its rows. The solver
can derive such a clause from one event e in m if every other event t in
that direction contradicts an earlier clause in m | t. For compression we
retain only rows required by e and the earlier clauses outside t.
"""
from collections import Counter
from math import gcd
from pathlib import Path
import argparse

def pts(D, a, b):
    c = D // a
    return [(D, 0), (0, D)] + [(x, y) for x in range(D + 1) for y in range(-D, D + 1) if (x > 0 or y > 0) and (x, y) not in ((D, 0), (0, D)) and (y % c == 0) and ((x - b * (y // c)) % a == 0)]

def det(a, b):
    return a[0] * b[1] - a[1] * b[0]

def direction(x, y):
    g = gcd(x, y)
    if (x, y) < (0, 0):
        g = -g
    return (x // g, y // g)

class Inst:

    def __init__(self, D, a, b):
        self.P = P = pts(D, a, b)
        self.n = n = len(P)
        G = self.G = [sum((1 << j for j, q in enumerate(P) if abs(det(p, q)) <= D * D)) for p in P]
        F = self.F = {}
        M = self.M = {}
        for i, (x, y) in enumerate(P):
            for j, (u, v) in enumerate(P[:i + 1]):
                if not G[i] >> j & 1:
                    continue
                m = 1 << i | 1 << j
                K = [direction(x, y)] if i == j else [direction(x + u, y + v), direction(x - u, y - v)]
                M[m] = K
                for d in K:
                    F.setdefault(d, []).append(m)

def cases(D):
    return [(a, b) for a in range(1, D + 1) if D % a == 0 for b in range(a)]

def bit(a):
    return (a & -a).bit_length() - 1

def bits(a):
    while a:
        b = a & -a
        yield (b.bit_length() - 1)
        a ^= b

def keys(m):
    return (bit(m), m.bit_length() - 1)
D8 = [[(8, 0), (0, 8), (1, -5), (2, 6), (3, -7), (4, -4), (4, 4), (5, -1), (5, 7), (6, 2), (7, -3), (7, 5)]]
D8.append([(x, -y if x else y) for x, y in D8[0]])

class Proof(Inst):
    """Compress a search into a rooted acyclic graph, retaining only used clauses."""

    def __init__(self, D, a, b):
        super().__init__(D, a, b)
        self.D = D
        self.rmax = 12 if D <= 12 else 11
        self.exc = 0
        for e in D8:
            if set(e) <= set(self.P):
                self.exc = sum((1 << self.P.index(u) for u in e))
        self.nodes = {}
        self.bad = [[] for i in range(self.n)]
        for i in range(self.n):
            for j in range(i):
                if not self.G[i] >> j & 1:
                    self.store(1 << i | 1 << j, ('bad', i, j))
        self.opts = {m: tuple(((d, [t for t in self.F[d] if t != m]) for d in ds)) for m, ds in self.M.items()}

    def store(self, m, data):
        if m not in self.nodes:
            self.nodes[m] = data
            i = bit(m)
            self.bad[i].insert(0, m)
        return m

    def immediate(self, m):
        if self.exc and self.exc & ~m == 0:
            return self.store(self.exc, ('exc',))
        for i in bits(m):
            for b in self.bad[i]:
                if b & ~m == 0:
                    return b
        if m.bit_count() > self.rmax:
            t = m
            while t.bit_count() > self.rmax + 1:
                t &= t - 1
            self.nodes.setdefault(t, ('card',))
            return t
        return 0

    def derive(self, s, G):
        """Refute s by propagating pair conflicts, then branching on a shortest list of alternative events."""
        if (b := self.immediate(s)):
            return b
        G = G[:]
        N = (1 << self.n) - 1
        for k in bits(s):
            N &= G[k]
        assert s & ~N == 0
        while 1:
            count = 0
            for j in bits(N):
                for i in bits(N & G[j] & (1 << j + 1) - 1):
                    m = 1 << i | 1 << j
                    n = s | m
                    C = N & G[i] & G[j]
                    if n in self.nodes or n.bit_count() > self.rmax:
                        found = True
                    else:
                        found = False
                        for d, K in self.opts[m]:
                            if any((t & ~C == 0 and G[bit(t)] >> t.bit_length() - 1 & 1 and ((t | n).bit_count() <= self.rmax) for t in K)):
                                continue
                            refs = [self.immediate(n | t) for t in K]
                            assert all(refs)
                            b = m
                            for t, r in zip(K, refs):
                                b |= r & ~t
                            self.store(b, ('cut', m, d, refs))
                            found = True
                            break
                    if found:
                        if i == j:
                            G[i] = 0
                            N &= ~(1 << i)
                        G[i] &= ~(1 << j)
                        G[j] &= ~(1 << i)
                        if s >> i & 1:
                            N &= ~(1 << j)
                        if s >> j & 1:
                            N &= ~(1 << i)
                        if s & ~N:
                            z = self.immediate(s)
                            assert z
                            return z
                        count += 1
            if count == 0:
                break
        best = 9999
        for j in bits(s):
            for i in bits(s & (1 << j + 1) - 1):
                m = 1 << i | 1 << j
                for d, K in self.opts[m]:
                    if any((t & ~s == 0 for t in K)):
                        continue
                    avail = [t for t in K if t & ~N == 0 and G[bit(t)] >> t.bit_length() - 1 & 1 and (not self.immediate(s | t))]
                    if len(avail) < best:
                        best = len(avail)
                        Best = (m, d, K, avail)
        assert best < 9999, (self.P, s)
        m, d, K, avail = Best
        for t in sorted(avail, key=lambda t: (t & ~s).bit_count()):
            self.derive(s | t, G)
            if (r := self.immediate(s)):
                return r
        refs = [self.immediate(s | t) for t in K]
        assert all(refs)
        b = m
        for t, r in zip(K, refs):
            b |= r & ~t
        self.store(b, ('cut', m, d, refs))
        return b

    def cert(self):
        root = self.derive(3, self.G)
        out = {}

        def dfs(m):
            if m in out:
                return
            t = self.nodes[m]
            if t[0] == 'cut':
                for r in t[-1]:
                    dfs(r)
            out[m] = t
        dfs(root)
        return out

def pack(items, s):
    return sum((u << s * i for i, u in enumerate(items)))

def pw(P):
    return pack((x + 64 * (y + 24) for x, y in P), 12)

def params(D, a, b, P):
    p = Proof(D, a, b)
    return (str(D), str(p.rmax), str(len(P)), hex(pw(P)), str(p.exc))

def encode(D, a, b, P, out):
    """Serialize the proof for Engine.lean. Include explicit incompatible pairs omitted during search."""
    p = Proof(D, a, b)
    assert p.P == P
    rec = {}

    def step(m, node):
        if node[0] == 'bad':
            i, j = node[1:]
            return 1 + i * 4 + j * 256
        if node[0] == 'card':
            assert m.bit_count() > p.rmax
            return 2
        if node[0] == 'exc':
            assert p.exc and m & p.exc == p.exc
            return 3
        _, e, d, R = node
        i, j = keys(e)
        H = {t: r for t, r in zip([t for t in p.F[d] if e != t], R)}
        keysP = [abs(det(d, q)) for q in P]
        inds = sorted(range(p.n), key=lambda i: keysP[i])
        rr = []
        for t, x in enumerate(inds):
            if keysP[x] == 0 and 1 << x != e:
                rr.append(rec[H[1 << x]][0])
            for y in inds[t + 1:]:
                if keysP[y] != keysP[x]:
                    break
                g = 1 << x | 1 << y
                if g == e:
                    continue
                if g not in H:
                    assert abs(det(P[x], P[y])) > D * D
                    if g not in rec:
                        rec[g] = (len(rec), step(g, ('bad', x, y)))
                    H[g] = g
                ref = H[g]
                assert ref & ~(m | g) == 0
                rr.append(rec[ref][0])
        return 4 * i + 256 * j + (d[0] + 48 << 14) + (d[1] + 48 << 21) + (pack(inds, 6) << 28) + (pack(rr, 11) << 28 + 6 * p.n)
    for m, node in out.items():
        if m in rec:
            assert node[0] == 'bad'
            continue
        z = step(m, node)
        rec[m] = (len(rec), z)
    assert len(rec) <= 2048
    assert list(rec)[-1] & ~3 == 0
    return (pack(rec, 64), [z for _, z in rec.values()])

def bn(D, a, b):
    return f'b_{D}_{a}_{b}'

def name(D, a, b):
    return f'r_{D}_{a}_{b}'
header = """import Sound
namespace Gale
set_option maxHeartbeats 30000000
set_option maxRecDepth 25000
set_option linter.style.longLine false

"""

def make(D, a, b, P, out, counts, sizes, nchunk=60):
    title = f'{D}_{a}_{b}'
    board = bn(D, a, b)
    rs = name(D, a, b)
    masks, zs = encode(D, a, b, P, out)
    counts.update((i % 4 for i in zs))
    sizes.append((len(P), len(zs)))
    B = '⟨' + ','.join(params(D, a, b, P)) + '⟩'
    out = f'def {board} : Board := {B}\nprivate def words_{title} : ℕ := {hex(masks)}\n'
    start = f'start {board} words_{title}'
    for i in range(0, len(zs), nchunk):
        chunk = zs[i:i + nchunk]
        k = i + len(chunk)
        zz = '[\n  ' + ',\n  '.join(map(hex, chunk)) + ']'
        out += f'private theorem pref_{title}_{k} : Prefix {board} words_{title} {k} :=\n  extend ({start}) {zz} (by decide +kernel)\n'
        start = f'pref_{title}_{k}'
    out += f'theorem {rs} : Rejects {board} := finish (k := {len(zs) - 1}) {start} (by decide +kernel)\n'
    return out

def address(D, a, b, P):
    c = D // a
    index = []
    for t in range(2 * a + 1):
        for k in range(c + 1):
            x = b * (t - a) % a + a * k
            y = c * (t - a)
            if x <= D and (x, y) > (0, 0):
                index.append(P.index((x, y)))
            else:
                index.append(0)
    return pack(index, 6)

def submit(ds, data):
    imports = 'import Tables\n' + ''.join((f'import Search{D}\n' for D in ds))
    src = imports + '\nnamespace Gale\nset_option maxHeartbeats 4000000\nset_option maxRecDepth 14000\nset_option linter.style.longLine false\n'
    for D in ds:
        jobs = []
        proof = []
        for a, b, P, out in data[D]:
            c = D // a
            jobs.append(f'({a},{b},{c})')
            nm = 'w_' + bn(D, a, b)
            z = address(D, a, b, P)
            src += f'\nprivate theorem {nm} : Works {D} {a} {b} {c} :=\n  fromBoard {bn(D, a, b)} {a} {b} {c} {hex(z)} (by decide +kernel) {name(D, a, b)}\n'
            proof.append(f'.more {nm} (')
        src += f"\ntheorem done_{D} : Complete {D} :=\n  closeDocket {D} [{','.join(jobs)}] (by decide) (by decide +kernel)\n    ({chr(10).join(('     ' + line for line in proof))}.nil{')' * len(jobs)})\n"
    return src + 'end Gale\n'


def closing(ds):
    cases = ' ∨ '.join(f'D = {d}' for d in ds)
    patterns = '|'.join('rfl' for _ in ds)
    proofs = ''.join(f'  · exact done_{d}\n' for d in ds)
    return f"""
namespace Gale
theorem complete {{D : ℕ}} (lo : 0 < D) (hi : D ≤ 19) : Complete D := by
  have cases : {cases} := by omega
  rcases cases with {patterns}
{proofs}#print axioms complete
end Gale
"""


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--out', type=Path)
    out = parser.parse_args().out
    if out:
        out.mkdir()

    def submit_file(name, text):
        payload = text.encode('utf-8')
        if out:
            (out / name).write_bytes(payload)
        elif (Path(__file__).parent / name).read_bytes() != payload:
            raise SystemExit(f'{name} does not match')

    ds = range(1, 20)
    data = {}
    counts, sizes = Counter(), []
    for d in ds:
        modules = []
        data[d] = []
        for a, b in cases(d):
            proof = Proof(d, a, b)
            entry = (a, b, proof.P, proof.cert())
            data[d].append(entry)
            modules.append(make(d, *entry, counts, sizes))
        submit_file(f'Search{d}.lean', header + '\n'.join(modules) + '\nend Gale\n')
        print(f'D={d:2}  boards={len(modules):2}', flush=True)
    submit_file('Coverage.lean', submit(ds, data) + closing(ds))
    print('boards', len(sizes), 'largest board', max(n for n, _ in sizes))
    print('clauses', sum(counts.values()), 'largest proof', max(k for _, k in sizes))
    print('cuts', counts[0], 'incompatible', counts[1],
          'cardinality', counts[2], 'exceptional', counts[3])
    if not out:
        print('All 20 certificate modules match byte for byte.')


if __name__ == '__main__':
    main()
