"""Exact arithmetic checks for the d=3 proof. Python 3.10+."""
from fractions import Fraction as F
from math import ceil, floor, gcd
from itertools import combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run without -O.")


def d(x):
    return abs(x - round(x))


def windows(intervals, v, y):
    for a,b in intervals:
        for j in range(ceil(a*v+y-1),floor(b*v-y)+1):
            u,w = max(a,(j+y)/v), min(b,(j+1-y)/v)
            if u <= w:
                yield u,w


def localize():
    I = [(F(0),F(1,2))]
    for v in (1,2,6,3,5):
        I = list(windows(I,v,F(1,8)))
    assert I == [(F(1,8),F(7,48)), (F(9,40),F(7,24)), (F(3,8),F(3,8)), (F(17,40),F(7,16))]
    for v in (7,9):
        I = list(windows(I,v,F(1,8)))
    assert I == [(F(1,8),F(1,8)), (F(17,72),F(15,56)), (F(3,8),F(3,8))]
    print("Both closed-window localizations agree.")


def compressed():
    # Verify literal equality of the compressed and full closed windows.
    y = F(1,8)+F(1,10**10)
    for m,k in ((6,5),(60,50),(600,500),(729,729)):
        keep = {0,k,-k,-m}
        for i in range(k.bit_length()):
            keep |= {2**i,-2**i}
        def result(indices):
            I = [(F(0),F(1,2))]
            for v in sorted({2,6} | {abs(1+4*j) for j in indices}):
                I = list(windows(I,v,y))
            return I
        assert result(keep)==result(range(-m,k+1))
        assert result(keep)==[(F(1,4)-(F(1,4)-y)/(4*k+1),F(1,4)+(F(1,4)-y)/(4*m-1))]
    print("Compressed and full windows agree for four sample sizes.")


def constants():
    p = F(251,1000)
    bad = (p-F(5,4)*p*p)/(1-p)**2
    assert 3*bad < 1 and bad+2*p/(1-p) < 1
    assert 3/(1-3*p) < 13
    D = 4_000_000
    assert F(175,10000)-F(2,D)-F(48,100000)-F(24,D) > F(1,64)
    print("Conditional probabilities, recursion factor and screen fraction checked.")


def tilings():
    # Rotate the first start to zero. All exact tilings are made of intervals
    # of lengths 6,3,2 in 24 cells, so all other starts are on this grid.
    valid = {}
    for rates in combinations_with_replacement(range(1,4),4):
        if rates[0] != 1 or {2,3}.issubset(rates):
            continue
        count = 0
        for starts in product((0,), *(range(24//r) for r in rates[1:])):
            def covered(j,i):
                r = rates[i]
                return (j-starts[i]) % (24//r) < 6//r
            if any(sum(covered(j,i) for i in range(4)) != 1 for j in range(24)):
                continue
            count += 1
            contacts = sorted((s+k*24//r,i) for i,(s,r) in enumerate(zip(starts,rates)) for k in range(r))
            offsets = [(-r*s-3)%24 for r,s in zip(rates,starts)]
            for idx,(j,i) in enumerate(contacts):
                prev = contacts[idx-1][1]
                phases = [(r*j+a)%24 for r,a in zip(rates,offsets)]
                assert phases[i] == 21 and phases[prev] == 3
                assert all(3 < p < 21 for k,p in enumerate(phases) if k not in (i,prev))
                assert rates[i]+rates[prev] in (2,3,4)
                if rates == (1,1,2,2):
                    assert 2 in (rates[i],rates[prev])
            for i in range(4):
                for j in range(4):
                    if i == j:
                        continue
                    inv = (rates[j]*offsets[i]-rates[i]*offsets[j]) % 24
                    if rates == (1,1,1,1):
                        assert inv in (6,12,18)
                    if rates == (1,1,1,3) and rates[i] == rates[j] == 1:
                        assert inv in (8,16)
                    if rates == (1,1,2,2) and rates[i] != rates[j]:
                        assert inv in (9,15)
            assert rates in ((1,1,1,1),(1,1,1,3),(1,1,2,2))
        if count:
            valid[rates] = count
    assert len(valid) == 3
    print("Exact tilings with labelled rows and one start anchored", valid)


def correlations():
    # Exact interval cardinalities for every multiplier in test denominators.
    for D in (1002,4094,10006):
        y = F(1,8)+F(1,100000000)
        I = [j for j in range(D) if min(j,D-j) < D*y]
        target = [min(j,D-j)>D*y and min(24*j % D,(-24*j) % D)*100000 > 24*D for j in range(D)]
        ex = min(sum(target[m*j % D] for j in I) for m in range(2,D//2+1) if gcd(m,D)==1)
        assert ex*100 > D
        print(f"Order {D}, minimum usable residues over all nontrivial units up to sign: {ex}")


def case(n):
    m,k,J = 6*n,5*n,n**3
    M = 2*(8*m-1)*n**3
    bar = F(3,8)-F(1,8*(8*m-1))
    assert (M*bar).denominator == 1
    L = (8*J+2)*M
    T = (L*bar + J + F(1,2))/(L+1)
    delta = F(3,8)-T
    y0 = F(1,2)-T
    D = T.denominator
    assert D % 4 == 2 and D > 4_000_000 and D >= 1/(8*delta)
    assert 0 < T-bar < F(1,8*M)
    assert delta < F(3,10**8) and delta*M > 10**9
    assert d(L*T)==y0 and (L*T)%1==y0
    assert d(7*(T+F(1,2))) < y0
    # Verify the coarse progression extrema on a permitted branch using
    # monotonicity of the unreduced progression, without enumerating J speeds.
    def P(x,m,k):
        a = (x%1)-F(1,4)
        z = [F(1,4)+(1+4*j)*a for j in (-m,k)]
        assert 0 < min(z) <= max(z) < 1
        return min(d(2*x),d(6*x),*(d(v) for v in z))
    def coarse(t):
        return min(P(-2*t,m,k),P(2*M*t,J,J),*(d(v*t) for v in (3*M,M-2,M+6,7)))
    assert coarse(T)==y0
    # Grid checks near the points needed in the two parity arguments.
    def grid(x):
        return (round(x*M-F(1,8))+F(1,8))/M
    for mu in (F(-1,2),0,F(1,2),F(21,20),F(11,10)):
        t = grid(F(3,8)+mu*delta)
        assert coarse(t)>y0
        if mu==F(1,2):
            assert coarse(t+F(1,2))>y0
        if mu > 1:
            assert t-F(3,8)>delta
    # An exact point on the fast-row progression. No exclusion of triples
    # for this particular Q is inferred from this local arithmetic check.
    q0 = ((D//2-1)*pow(T.numerator,-1,D)-1)%D
    Q = q0 + D*(L+1)
    assert Q % 2 == 1 and ((Q+1)*T)%1 == F(1,2)-F(1,D)
    eta = F(1,D*(Q+1))
    t = T+eta
    y = y0-eta
    assert y > F(1,8) and eta < delta/1000
    assert (Q*t)%1==y and coarse(t)>y
    assert Q*eta*(1+F(1,L)) < 2*y
    h = (M*t)%1
    X,Z,r = 3*h,3*h+(-2*t)%1,4*h-F(1,2)
    assert Z-X == 2*y and abs(h-F(1,8))<=delta/100
    assert X<3*y-r-abs(r) and Z>1-3*y-r+abs(r)
    for u in ((X+y)/2,(X+y+1)/2):
        assert d(u)>y and d(u+4*M*t)>y
        assert d(2*u-3*M*t)==y and d(2*u+(2-3*M)*t)==y
    # The full box used for the joins, including both signs of the offset.
    for h,sigma in product((F(1,8)-delta/100,F(1,8)+delta/100),(-123*delta/100,delta-eta)):
        X,Z,r = 3*h,3*h+F(1,4)+2*sigma,4*h-F(1,2)
        assert X<3*y-r-abs(r) and Z>1-3*y-r+abs(r)
    print(f"n={n}, y0={y0}, D={D}, fast contact and coarse bounds verified.")


if __name__ == "__main__":
    localize()
    compressed()
    constants()
    tilings()
    correlations()
    for n in (100000,100001,100003,200000,1000000):
        case(n)
    print("PASS")
