"""Independent end-to-end examples and exact stress tests of the lifted route."""
from pathlib import Path
from random import Random
from lift import *

HERE = Path(__file__).resolve().parent
rng = Random(5677)

def lifted(S):
    """Take q=(0,1) and bypass the direct singleton shortcut."""
    n = len(S)
    R = [(y+1)%3-1 for x,y in S]
    rows = [(x,y,r) for (x,y),r in zip(S,R)]+[(0,0,-3)]
    E = [tuple(int(i==j) for i in range(n)) for j in range(n)]
    A = E + [tuple((r-y)//3 for (_,y),r in zip(S,R))]
    C = [tuple(3*a for a in v) for v in E]+[tuple(R)]
    for e in singles(rows):
        f = next(singles(quotient(rows,e)),None)
        if f:
            return verify(S,group(group(A,e),f),group(group(C,e),f))
    raise AssertionError(S)

def main():
    assert __debug__
    S = json.loads((HERE/'standard.json').read_text())
    assert not list(singles(S))
    C = certificate(S)
    assert C['scale']=='4/3'
    # Verify the connection to Ten.U directly in its original coordinates.
    # Each signed triple specifies a row of U using one-based indices.
    triples=[(3,10,-12),(2,10,-11),(3,9,-11),(-1,-8,10),(-4,-7,12),
             (-1,-7,9),(-5,-6,12),(-4,-6,11),(-1,-6,8),(-3,-5,9)]
    def image(col):
        return [sum(col[abs(i)-1]*(1 if i>0 else -1) for i in row) for row in triples]
    for y in zip(*S):
        assert image(y)==[0]*10
    W=[image(col) for col in C['integer_columns']]
    F=[image(col) for col in C['triple_columns']]
    assert F==[[3*x for x in col] for col in W]
    cof=[(-1)**i*determinant(W[:i]+W[i+1:]) for i in range(11)]
    assert all(cof) and len(set(map(abs,cof)))==11
    assert primitive(cof)==C['normalized_signed_minors']
    assert json.loads(json.dumps(C)) == json.loads((HERE/'standard-certificate.json').read_text())
    T = [(x+10*y,11*x+111*y) for x,y in S]
    assert applicable(T)=='ternary singleton'
    assert certificate(T)['scale']=='4/3'
    cases = [S]
    # C and B level midpoint and width ties, including the exceptional c=h=0.
    for a in range(4):
        for h in range(3):
            for c in range(3):
                if a==h==c==0:continue
                cases.append(sorted({(x,y) for y,z,r in [(1,0,h),(2,c,h),(3,c,a)]
                                     for x in [z-r,z+r]}.union({(a,0)} if a else set())))
    for b in range(1,4):
        cases.append([(x,y) for y in range(b+1) for x in range(1 if y==0 else -4,5)])
    for _ in range(250):
        pts=set()
        for i in range(rng.randrange(3,15)):
            x,y = rng.randrange(-9,10),rng.randrange(4)
            if y or x:pts.add((x if y else abs(x),y))
        if len(pts)>=3 and any(det(u,v) for u,v in combinations(pts,2)):
            cases.append(sorted(pts))
    for pts in cases:
        rng.shuffle(pts)
        pts=[(t*(x+10**30*y),t*y) for x,y in pts for t in [rng.choice((-1,1))]]
        lifted(pts)
    print('standard and ternary certificates valid, forced lift verified on',len(cases),'lists')

if __name__=='__main__':
    main()
