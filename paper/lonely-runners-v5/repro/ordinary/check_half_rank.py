"""Finite checks of the divisor grouping and translated mesh estimates."""
from fractions import Fraction as F
from math import gcd, prod, lcm
from itertools import combinations


def divisors(n):
    return [a for a in range(1, n+1) if n % a == 0]


def large_part(n, cutoff):
    for i in range(2, cutoff+1):
        while n % i == 0:
            n //= i
    return n


def omega(n):
    return sum(len(divisors(d)) == 2 for d in divisors(n))


def masks():
    count = 0
    for m in (12, 30, 60, 105, 210, 420, 630):
        ds = divisors(m)
        for tests in combinations(ds[1:], 3):
            coeff = {}
            for a in ds:
                coeff[a] = int(all(a % t for t in tests)) - sum(
                    z for e,z in coeff.items() if a % e == 0)
                assert abs(coeff[a]) <= 2**omega(a)
            for cutoff in (2, 3, 5):
                groups = {}
                for a in ds:
                    groups.setdefault(large_part(a, cutoff), []).append(a)
                for x in ds:
                    total = 0
                    for R, group in groups.items():
                        val = sum(coeff[a] for a in group if x % a == 0)
                        assert abs(val) <= (2**omega(R) if x % R == 0 else 0)
                        total += val
                    assert total == int(all(x % t for t in tests))
                    count += 1
    return count


def mesh():
    count = 0
    for v in range(1, 23):
        for u in range(1, 23):
            if u == v:
                continue
            g = gcd(u, v)
            h, d = max(u, v)//g, v//g
            for a in divisors(v):
                w = v//a
                assert a*gcd(w,u) == g*gcd(a,d)
                # Differences counted by explicit pairs, including ties.
                L = lcm(w,u)
                bins = [0]*L
                for i in range(w):
                    for j in range(u):
                        bins[(i*(L//w)-j*(L//u)) % L] += 1
                assert set(bins) == {gcd(w,u)}
                for N, shift in ((9,F(0)),(13,F(1,17)),(19,F(1,2*L))):
                    r, s = F(2,N*v), F(1,N*u)
                    total = F(0)
                    for j, mult in enumerate(bins):
                        x = (F(j,L)+shift) % 1
                        total += mult*max(0,min(2*r,2*s,r+s-min(x,1-x)))
                    assert total <= F(8,a*N*N)+F(8*gcd(a,d),N*a*h)
                    count += 1
    return count


def small_divisor():
    # N=t^20, thresholds N^(.1), N^(.15), N^(1.05) integral.
    count = 0
    for t in (2,3,4):
        N = t**20
        for C in (1,2,5):
            for small in range(1, 300):
                if large_part(small, t*t) != 1:
                    continue
                for j in range(-25,26):
                    D = C*N//small+j
                    d = D*small
                    if (not C*N < d <= N*t or D > C*N or
                            large_part(D,t*t) != D):
                        continue
                    assert any(d % s == 0 and d//s <= C*N
                               for s in range(1,t**3+1))
                    count += 1
    assert count > 0
    return count


if __name__ == '__main__':
    print("Grouped signed masks:", masks())
    print("Translated interval meshes:", mesh())
    print("Small divisor extractions:", small_divisor())
