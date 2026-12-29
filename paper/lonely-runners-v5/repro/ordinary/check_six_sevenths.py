"""Outward-rounded certificate for SIX_SEVENTHS.md. Python 3, no packages."""
from functools import lru_cache
from math import isqrt
from fractions import Fraction as Q

D = 50000             # reciprocal totient grid
P = 2000              # primes and moment exponent
M = 10**17            # probability units
X = 3000              # position grid
S = 112000            # fractions of the total speed count
CAP = S // 7


def ceildiv(a, b):
    return -(-a // b)


def distribution():
    # Upper envelope for Pr(odd-part reciprocal >= j/D), either parity.
    # The last state includes all overflow.
    h = {D: M}
    end = 4 * D
    for p in range(3, P + 1, 2):
        if any(p % j == 0 for j in range(3, isqrt(p) + 1, 2)):
            continue
        g = h.copy()
        for i, z in h.items():
            j = min(end, ceildiv(p * i, p - 1))
            g[i] -= z // p
            g[j] = g.get(j, 0) + ceildiv(z, p)
        h = g
    # E(tail**P) <= exp(2) < 8, with cutoff factor 1.008.
    err = ceildiv(8 * M * 125**P, 126**P)
    assert err * 10**6 < M
    out = [0] * (end + 1)
    v = err
    for j in range(end, -1, -1):
        v += h.get(j, 0)
        out[j] = min(M, v)
    return out


def prices():
    lower = []
    upper = []
    for i in range(X // 2):
        # Cells (u,v]. Bounds are computed at the unfavorable endpoints.
        u, v = Q(i, X), Q(i + 1, X)
        if v <= Q(1, 100):
            b, c = Q(3, 10), Q(1, 5)
        else:
            b = c = Q(0)
            y = Q(1, 2)
            while y < 1:
                length = min(u, (1-v)*(1/y-1))
                b += length
                if 5*y < 4-2*v:
                    c += length
                y *= (1+v)/(1-v)
        assert b >= Q(1, 4) and c > 0 and b >= c
        lower.append((int(D*b), int(D*c)))
    for i in range(X//2, 5*X//6):
        upper.append(int(D * min(Q(i,X), 2-2*Q(i+1,X))))
    return lower, upper


def verify():
    lo, hi = prices()
    h = distribution()
    # A zero budget and any positive price require the overflow bound at most.
    @lru_cache(None)
    def ratios(budget):
        return [min(len(h)-1, ceildiv(i*S*125, 126*max(1, budget)))
                for i in scores]

    # Remap prices to a short array. Both ratios and budgets use integer grids.
    scores = sorted(set(hi) | {v for p in lo for v in p})
    index = {v:i for i,v in enumerate(scores)}
    lo = [(index[b], index[c]) for b,c in lo]
    hi = [index[v] for v in hi]
    scale = 2 * X * M

    @lru_cache(None)
    def low(bu, cu):
        rb, rc = ratios(bu), ratios(cu)
        return sum(h[max(rb[i],rc[j])] for i,j in lo)

    @lru_cache(None)
    def high(bu):
        r = ratios(bu)
        return (sum(h[r[i]] for i in hi[:X//6]),
                sum(h[r[i]] for i in hi[X//6:]))

    # f counts unassigned holes. a counts odd replacements. Both in units 1/S.
    # In a rectangle f in [l,r], a in [u,v], always a <= f.
    def bound(r,u,v):
        T = min(CAP, 10*r)
        odd = low(T+r, T) + sum(high(T))
        e1, e2 = high(2*v)
        even = low(2*(2*r-u), 2*v) + e1 + min(e2, ceildiv((r-u)*scale, S))
        return ceildiv((odd+even)*S*1000, scale)

    def check(l,r,u,v,goal):
        v = min(v,r)
        if v < u:
            return 0, 0
        m = bound(r,u,v)
        if m <= goal*l:
            return 1, ceildiv(m,l)
        if r-l >= v-u and r-l > 1:
            z = (r+l)//2
            left = check(l,z,u,v,goal)
            right = check(z,r,u,v,goal)
        elif v-u > 1:
            z = (u+v)//2
            left = check(l,r,u,z,goal)
            right = check(l,r,z,v,goal)
        else:
            raise AssertionError(("box did not close",l,r,u,v,m,m/l))
        return left[0]+right[0], max(left[1],right[1])

    assert S % 16000 == S % 7 == X % 300 == 0
    assert 44**2*8 < 16000
    cuts = [S//16000, S//100, S//20, S//10, S//8, CAP]
    for l,r in zip(cuts, cuts[1:]):
        n,t = check(l,r,0,r,990)
        print(f"{Q(l,S)} to {Q(r,S)}: {n} boxes, count at most {t}/1000 of f")
    print("All positive limiting deficits excluded.")


if __name__ == "__main__":
    verify()
