"""Exact exponent and finite tensor checks for TWO_PASSES.md."""
from fractions import Fraction as F
from itertools import product

CASES = [(F(277,2000), F(75,10000)), (F(33, 250), F(18,1000)), (F(7,50), F(2,1000))]
L = 65536
p = F(3, 5)
R = p**2 * (1 - p/3)
D = 1 + p - p**2 / (2*R)
S = p**2 * (1 - 2*p/3 + p**2/6) / (2*R)


def margins(g, d, u, j, f, loss):
    h, t = 3-g, 1-d
    beta, gamma = t-u, t-j
    c = gamma-f
    X, Z = h-u-j, beta+c
    a = c-3*d
    w = a-F(1,1000)
    v = (a-d-loss)/2
    s = a-v-F(1,10000)
    E = max(F(1,4), 3*(2*Z-X-2*s))
    m = a-(2*Z-X)/2
    J = max(3*g, (beta+gamma+2*t-h)/2)
    sigma = F(29,100)
    yield 'owner', t-2*g
    yield 'small', F(39,100)-2*g
    yield 'mark', F(1,2)-F(3,2)*d-F(39,100)
    yield 'decor', F(78,100)-2*sigma-g
    yield 'match', gamma-d-2*sigma-g
    yield 'pair', X-2*max(beta,gamma)
    yield 's', s
    yield 'v', v
    yield 'w', w
    if loss == CASES[0][1]:
        yield 'seven', X-7*E
        yield 'line', 5*X/7-Z
        yield 'lineFactor', 2*X/3-F(13,3)*E
        yield 'one', m
        yield 'smallPencil', m+X/9-F(1,2)
        yield 'smallNet', m+X/3-F(11,12)
        yield 'two', m+X/9-F(11,6)*E
        yield 'three', m+X/3-F(7,2)*E
    elif loss == CASES[1][1]:
        yield 'smooth8', X-8*E
        yield 'smoothline', F(1,8)-Z+2*X/3
        yield 'smoothcount', m-4*E+X/3
        yield 'smoothone', m
    else:
        yield 'pointBound', s-F(3,10)
    yield 'balancedForward', min(c, X/2-t)-4*d if u == j == 0 else F(1)
    yield 'balancedReverse', X-2-6*d if u == j == 0 else F(1)
    yield 'balancedLabel', c-5*d if u == j == 0 else F(1)
    yield 'singular', m-2*(2*Z-X-2*s)
    yield 'highDegree', a-(2*Z-X)/3-v-F(1,20000)
    yield 'first', D*X+S*w-(1+p)*Z
    yield 'swapOne', a-w-2*w/L
    yield 'swapTwo', a-2*(v+2*v/L)
    yield 'swapCurve', F(1,20000)-v/L
    yield 'six', 7*X+8*v-12*Z
    yield 'rank', F(7,2)*X+4*v-6*Z
    yield 'global', 5*X+4*v-8*Z
    yield 'forward', gamma-J-4*d
    yield 'collision', sigma-4*d
    yield 'reverse', beta-J-2*d


def vertices(G):
    for i, j, k, l, m in product(range(2), repeat=5):
        g = i*G
        d = j*g/2
        u = k*(g-2*d)
        yield g, d, u, l*u, m*g


def check_bounds(G, loss):
    assert (R, D, S) == (F(36,125), F(39,40), F(33,80))
    lows = {}
    for point in set(vertices(G)):
        for name, value in margins(*point, loss):
            if name not in lows or value < lows[name][0]:
                lows[name] = value, point
    for name, (value, point) in lows.items():
        print(f'{name:12} {str(value):16} {float(value):.9f}')
        assert value > 0, (name, point, value)
    return lows


def finite_scores(k):
    # The slice has s2 ranging from max(0, pk-i-j) to min(k, k+pk-i-j).
    m = k*3//5
    assert 5*m == 3*k
    lengths = [k+1-abs(m-i-j) for i in range(m+1) for j in range(m+1)]
    r = sum(lengths)
    y = (k+m)*r - ((k+1)**2*(m+1)**2-r)//2
    aux = sum(l*(l-1)//2 for l in lengths)
    # Sum the same lengths and their squares in closed form.
    assert r == (k+1)*(m+1)**2 - m*(m+1)*(m+2)//3
    assert 2*aux == k*(k+1)*(m+1)**2 - (2*k+1)*m*(m+1)*(m+2)//3 + m*(m+2)*(m+1)**2//6
    if k <= 25:
        slices = {}
        hist = [0]*(2*k+2*m+1)
        for a, b, i, j in product(range(k+1), range(k+1), range(m+1), range(m+1)):
            hist[a+b+i+j] += 1
            if a+b+i+j == k+m:
                slices.setdefault((i,j), []).append(b)
        assert y == (k+m)*hist[k+m] - sum(hist[:k+m])
        assert sorted(map(len, slices.values())) == sorted(lengths)
        assert all(max(v)-min(v)+1 == len(v) for v in slices.values())
    return F(y, k*r), F(aux, k*r)


def finite_test(G, loss, k):
    m = 3*k//5
    r = (k+1)*(m+1)**2 - m*(m+1)*(m+2)//3
    y = (k+m)*r - ((k+1)**2*(m+1)**2-r)//2
    aux2 = k*(k+1)*(m+1)**2 - (2*k+1)*m*(m+1)*(m+2)//3 + m*(m+2)*(m+1)**2//6
    y_score, aux_score = F(y, k*r), F(aux2, 2*k*r)
    if k <= 200:
        assert (y_score, aux_score) == finite_scores(k)
    low = min(y_score*(3-g-u-j)+aux_score*(1-4*d-j-f-F(1,1000)) -
              (1+p)*(2-2*d-u-j-f) for g,d,u,j,f in vertices(G))
    if k == 10000:
        print('finite first margin at k=10000', low)
        assert low > 0


if __name__ == '__main__':
    for G, loss in CASES:
        print('cutoff', 3-G)
        lows = check_bounds(G, loss)
        for k in [*range(5, 201, 5), 10000]:
            finite_test(G, loss, k)
        assert lows['first'][0] == {F(277,2000): F(41,20000),
                                    F(33,250): F(671,80000),
                                    F(7,50): F(47,80000)}[G]
        if loss == CASES[0][1]:
            assert lows['three'][0] == F(419,60000)
            assert lows['rank'][0] == F(1,4000)
    surplus = F(7466287,9000000)-F(31,1000000)-F(76,3)*F(327,10000)
    print('ordered pair surplus', surplus)
    assert surplus > 0
