"""Exact integer checks for the two-clock identities. No external modules."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm


@lru_cache(None)
def divisors(n):
    return tuple(i for i in range(1, n+1) if n%i == 0)


def sign(v, m, choices):
    while (d := gcd(v, m)) != 1:
        v //= d
    r = v % m
    return choices[min(r, m-r)] * (1 if 2*r < m else -1)


def bits(b):
    while b:
        t = b & -b
        yield t.bit_length()-1
        b ^= t


def rotate(b, j, p):
    j %= p
    return (b >> j) | ((b & ((1 << j)-1)) << (p-j))


@lru_cache(None)
def blocks(n, p, v):
    # bit j of cells represents (j/p,(j+1)/p). knots includes endpoints.
    d = p // v
    w = d // n
    assert v*d == p and n*w == d
    rep = ((1 << p)-1) // ((1 << d)-1)
    cells = (((1 << (d-2*w))-1) << w)*rep
    knots = cells | ((1 << (d-w))*rep)
    return cells, knots


def clear(n, p, group):
    c = k = (1 << p)-1
    for v in group:
        a, b = blocks(n, p, v)
        c &= a
        k &= b
    prev = rotate(c, -1, p)
    jumps = {x:(1 if c >> x & 1 else -1) for x in bits(c ^ prev)}
    return c, k, jumps


def estimate(n, V, m, orientation, counts, examples):
    p = n*lcm(*V)
    A = tuple(v for v in V if sign(v, m, orientation) == 1)
    B = tuple(v for v in V if v not in A)
    a, ka, X = clear(n, p, A)
    b, kb, Y = clear(n, p, B)
    assert ka == (a | rotate(a, -1, p))
    assert kb == (b | rotate(b, -1, p))
    c, k, _ = clear(n, p, V)
    isolated = (k & ~(c | rotate(c, -1, p))).bit_count()
    assert c == a & b and k == ka & kb
    assert isolated == len(X.keys() & Y.keys())
    status = 'positive' if c else 'tight' if k else 'strict cover'
    counts[status] += 1
    if len(V) == n-1:
        counts['ordinary '+status] += 1
        assert k  # regression at these small counts
    if not (a and b) or not A or not B:
        return
    # D is the DFT of the cross-correlation of the jump sequences.
    # Build it in the integral group ring. Use the exact Green kernel
    # sum_{l=1}^{p-1} e(lj/p)/(4 sin^2(pi l/p))=(p^2-1)/12-j(p-j)/2.
    coeff = Counter()
    exact_orders = Counter()
    for x, sx in X.items():
        for y, sy in Y.items():
            r = (y-x)%p
            coeff[r] += sx*sy
            order = p//gcd(r, p)
            if n % (m*gcd(n, order)) == 0:
                assert sx == -sy
                exact_orders[order] += 1
            elif sx == sy and 'bad_modulus' not in examples:
                examples['bad_modulus'] = n,V,m,A,B,order,x,y,p
    assert sum(coeff.values()) == 0
    green = sum(val*((p*p-1)-6*j*(p-j)) for j,val in coeff.items())
    assert green == 12*(p*c.bit_count()-a.bit_count()*b.bit_count())
    assert coeff[0] == -isolated
    counts['Green identity'] += 1
    if not k:
        examples.setdefault('strict two groups', (n,V,m,A,B,p))
    for q in divisors(p):
        if n % (m*gcd(n, q)) != 0:
            continue
        # Separately integrate the open-cell sets at the two displacements.
        r = max(lcm(n*v,n*w,q) for v in A for w in B)
        assert p%r == 0
        step = p//r
        jcount = sum(xcount for order,xcount in exact_orders.items() if q%order == 0)
        assert jcount%2 == 0
        assert jcount == -sum(v for j,v in coeff.items() if j*q%p == 0)
        f0 = sum((a & rotate(b,j,p)).bit_count() for j in range(0,p,p//q))
        for h in {1,step}:
            f1 = sum((a & rotate(b,j+h,p)).bit_count() for j in range(0,p,p//q))
            assert 2*(f1-f0) == h*jcount
        counts['slopes and traces'] += 1
        if jcount and not isolated and len(V)==n-1:
            examples.setdefault('false signal at ordinary count', (n,V,m,A,B,p,q,jcount,c.bit_count()))


def main():
    counts, examples = Counter(), {}
    base = (1,2,3,4,5,6,8,10,12)
    for n in range(3,11):
        for size in range(max(2,n-2),min(n+1,len(base))+1):
            for V in combinations(base,size):
                for m in divisors(n):
                    if m < 3:
                        continue
                    labels = [x for x in range(1,(m+1)//2) if gcd(x,m) == 1]
                    for others in product((-1,1),repeat=len(labels)-1):
                        orientation = dict(zip(labels,(1,)+others))
                        estimate(n,V,m,orientation,counts,examples)
    for key,value in sorted(counts.items()):
        print(key, value)
    for key,value in sorted(examples.items()):
        print(key,value)
    assert counts['Green identity'] == 3611
    assert counts['slopes and traces'] == 28533
    assert examples['false signal at ordinary count'] == (4, (3,4,5), 4, (4,5), (3,), 240, 5, 4, 32)
    assert len(examples) == 3


if __name__ == '__main__':
    main()
