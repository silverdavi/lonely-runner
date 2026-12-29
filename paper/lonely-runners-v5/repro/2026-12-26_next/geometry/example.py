"""Exact independent containment and determinant checks for a sparse family."""

from math import gcd


def determinant(matrix):
    """Bareiss elimination, integer arithmetic only."""
    rows = [list(row) for row in matrix]
    sign, prev = 1, 1
    size = len(rows)
    for i in range(size-1):
        j = next((j for j in range(i, size) if rows[j][i]), None)
        if j is None:
            return 0
        if i != j:
            rows[i], rows[j] = rows[j], rows[i]
            sign = -sign
        pivot = rows[i][i]
        for j in range(i+1, size):
            for k in range(i+1, size):
                num = pivot*rows[j][k] - rows[i][k]*rows[j][i]
                rows[j][k], rem = divmod(num, prev)
                assert not rem
        prev = pivot
    return sign*rows[-1][-1]


def combine(*pairs):
    return [sum(s*vec[i] for s, vec in pairs) for i in range(len(pairs[0][1]))]


def basis(k):
    return [[int(i == j) for i in range(k)] for j in range(k)]


def check(d, M):
    t = d - 4
    assert d >= 5 and M >= 9*d*t
    Q = M**3
    points = [(1, 0), (0, 1), (1, 1), (1, -1), (2, 1), (1, 2)]
    points += [(Q**j, M*Q**j) for j in range(1, t+1)]
    n = len(points)
    U = [[-p[i] for p in points[2:]] for i in range(2)] + basis(d)
    assert n == d+2
    assert len({(s*x, s*y) for s in (1, -1) for x, y in points}) == 2*n
    for i in range(2):
        assert not any(combine(*[(p[i], u) for p, u in zip(points, U)]))

    # Work in input-column coefficients; the common denominator is Q^t.
    def apply(coefs):
        return combine(*zip(coefs, U))

    den = Q**t
    e = basis(n)
    coarse = [e[1], e[2], combine((1, e[3]), (-1, e[0])), e[4], e[5]]
    short = []
    for j in range(1, t+1):
        s = Q**(t-j)
        row = [-s, 0] + [-x*s if k < j+5 else 0
                         for k, (x, y) in enumerate(points[2:], 2)]
        assert max(map(abs, row))*Q <= 2*den
        expected = [0]*4+[0]*(j-1)+[den*Q**(m-j) for m in range(j, t+1)]
        assert apply(row) == expected
        short.append(row)
    cert = [combine((den, a)) for a in coarse]
    cert[4] = combine((1, cert[4]), (-2, short[0]))
    cert.extend(combine((1, short[j]), (2, short[j+1])) for j in range(t-1))
    cert.append(short[-1])
    assert len(cert) == d+1
    numer = max(sum(map(abs, row)) for row in zip(*cert))
    assert numer*Q <= den*(Q+6*t)
    assert 3*(Q+6*t) <= 4*Q
    columns = []
    for a in cert:
        v = apply(a)
        assert all(x % den == 0 for x in v)
        columns.append([x//den for x in v])
    minors = [abs(determinant(columns[:i]+columns[i+1:])) for i in range(d+1)]
    assert min(minors) and len(set(minors)) == d+1
    g = gcd(Q+6*t, Q)
    print(f'd={d} M={M} distinct nonzero minors={len(set(minors))}'
          f' dilation at most={(Q+6*t)//g}/{Q//g}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions are required.')
    for d in [5, 6, 10, 20, 32]:
        check(d, 9*d*(d-4))
