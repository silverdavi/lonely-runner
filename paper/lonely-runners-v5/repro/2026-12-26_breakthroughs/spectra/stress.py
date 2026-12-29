"""Exact arithmetic checks on the smaller core and the revised exclusion proof."""
from fractions import Fraction as F
from itertools import product, combinations
from math import floor

if not __debug__:
    raise RuntimeError("Run without -O")


def d(x):
    return abs(x - round(x))


def P(z, m, k):
    # Only used on the oriented arc for which the unreduced endpoints
    # are in one good lift. Check that premise for every invocation.
    e = z % 1 - F(1,4)
    a = F(1,4) + (4*k+1)*e
    b = F(1,4) - (4*m-1)*e
    assert 0 < a < 1 and 0 < b < 1
    return min(d(2*z), d(6*z), d(a), d(b))


def case(n):
    m, k, J = 6*n, 5*n, 10**6*n
    M = 2*(48*n-1)*J
    L = (8*J+2)*M
    w = (36*n-1)*J
    A = (8*J+2)*w + J
    T = (A+F(1,2))/(L+1)
    delta = F(3,8)-T
    y = F(1,2)-T
    D = T.denominator
    assert 0 < delta < F(1,8*(48*n-1))
    assert D > 4*10**6 and D % 4 == 2 and D >= 1/(8*delta)
    assert M % 8 == 0 and M*delta >= F(J,4)-F(1,8)
    assert 0 < F(1,8)-(M*T-w) < delta/100
    assert F(175,10000) - F(2,D) - F(12,1000) - F(6,D) > 0

    def fixed(t):
        return min(P(-2*t,m,k), P(2*M*t,J,J), d(3*M*t),
                   d((M-2)*t), d((M+6)*t), d(7*t))

    assert fixed(T) == y and L*T % 1 == y
    t0 = F(3,8) + F(1,8*M)
    assert min(fixed(t0), fixed(9*t0)) > y
    pair = t0 + F(round(M*delta/2), M)
    assert min(fixed(pair), fixed(pair+F(1,2))) > y
    for a in (1,2,3,n,10**80):
        Q = L+5+2*(L+1)*a
        eta = (F(1,8)+5*delta)/(Q+1)
        t = T+eta
        yQ = y-eta
        assert yQ>F(1,8) and fixed(t)>yQ and Q*t % 1 == yQ
        assert Q % 2 and Q*(L+1)*eta <= F(L,6)
        h = M*t-w
        X = 3*h
        Z = X + (-2*t)%1
        assert Z-X == 2*yQ
        for u in ((X+yQ)/2, (X+yQ+1)/2):
            assert d(u)>yQ and d(u+4*M*t)>yQ
            assert d(2*u-3*M*t)==d(2*u+(2-3*M)*t)==yQ

    for err in (F(1,4*M), F(3,4*M), delta/4, delta/2, delta, 2*delta):
        r = 8*(floor(delta/(4*err))+1)+1
        assert r*err > 2*delta and r*err <= 20*delta
        assert F(r,8*M) <= F(11,10)*delta
        assert fixed(r*t0)>y
    print(f"n={n}, D={D}, core and amplified grid pass")


def averages():
    single = 1-sum(F(1,n) for n in (2,5,21,421))
    assert single < F(25001,100000)
    assert 2*(25*single-20*F(1,16)-5) < F(1,100)
    assert (4*single-1)*20000 < 1
    for a in range(4,100000):
        assert F(1,8) <= F((a+7)//8,a) <= F(1,4)
    print("Finite averaging bounds and 99996 sample step sizes pass")


def contacts():
    # Check the possible contacts on a small eighth-turn refinement.
    # A label is retained only if all six pair inequalities hold.
    N = 128
    for rates in ((1,1,1,1), (1,1,1,2), (1,1,2,2), (1,2,2,2)):
        good = 0
        for i,j in ((i,j) for i in range(4) for j in range(4) if i!=j):
            a,b = (k for k in range(4) if k not in (i,j))
            x = [0]*4
            x[i], x[j] = N//8, -N//8
            for x[a],x[b] in product(range(N//8,7*N//8+1), repeat=2):
                for l,k in combinations(range(4),2):
                    r,s = rates[l],rates[k]
                    if r == s:
                        r=s=1
                    p = (s*x[l]-r*x[k]) % N
                    if 10000*min(p,N-p) <= 1249*(r+s)*N:
                        break
                else:
                    good += 1
                    assert rates in ((1,1,1,1),(1,1,2,2))
                    assert all((8*z)%N==0 and 0<min(z%N,(-z)%N)<N//2 for z in x)
        assert bool(good) == (rates[0]==rates[1] and rates[2]==rates[3])
        print(f"rates={rates}, surviving labelled contacts on the 128-grid={good}")


if __name__ == "__main__":
    averages()
    for n in (100000,100001,100003,200000,1000000,10**14):
        case(n)
    contacts()
    print("PASS")
