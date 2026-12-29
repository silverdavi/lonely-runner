"""Construct and verify a 4/3 certificate from a short dependence or ternary test.

Input is a JSON array of rows [x,y] of an integer Gale basis, one per generator.
For the short-dependence theorem, take the short dependence as the second
column. The argument also works if the columns only span the rational kernel.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from math import gcd
from collections import defaultdict

def primitive(v):
    g = gcd(*v)
    assert g
    if next(a for a in v if a) < 0:
        g = -g
    return tuple(x // g for x in v)

def combine(x, y, b):
    return tuple(i+b*j for i,j in zip(x,y))

def events(S):
    groups = defaultdict(list)
    for i,p in enumerate(S):
        groups[primitive(p)].append((i,i,0,p))
        for j in range(i):
            for sign in [-1,1]:
                z = combine(p,S[j],sign)
                groups[primitive(z)].append((i,j,sign,z))
    return groups

def singles(S):
    for g in events(S).values():
        if len(g)==1:
            yield g[0]

def quotient(S,e):
    """Project parallel to e and keep the remaining rows."""
    i,_,_,p=e
    k=next(j for j,v in enumerate(p) if v)
    return [tuple(p[k]*r[t]-p[t]*r[k] for t in range(len(p)) if t!=k)
            for j,r in enumerate(S) if j!=i]

def group(V,e):
    """Delete generator i or merge it into generator j."""
    i,j,b,_=e
    return [combine(v,V[i],-b) if k==j else v for k,v in enumerate(V) if i!=k]

def det(a,b):
    return a[0]*b[1]-a[1]*b[0]

def determinant(matrix):
    """Fraction-free elimination on a square integer matrix."""
    A=[list(r) for r in matrix]
    d=len(A)
    assert d and all(len(r)==d for r in A)
    sign=1
    prev=1
    for j in range(d-1):
        k=next((k for k in range(j,d) if A[k][j]),None)
        if k is None:
            return 0
        if k!=j:
            A[k],A[j]=A[j],A[k]
            sign=-sign
        for k in range(j+1,d):
            for l in range(j+1,d):
                z=A[j][j]*A[k][l]-A[k][j]*A[j][l]
                assert z%prev==0
                A[k][l]=z//prev
        prev=A[j][j]
    return sign*A[-1][-1]

def verify(S,A,C):
    """S is the Gale matrix. Columns of A are integral and 3W=U*C."""
    n=len(S)
    assert n>=3
    assert len(A)==len(C)==n-1
    assert all(len(c)==n and all(type(z) is int for z in c) for c in A+C)
    a,b=next((i,j) for i,j in combinations(range(n),2) if det(S[i],S[j]))
    D=det(S[a],S[b])
    def image(c):
        return [D*c[k]-det(p,S[b])*c[a]-det(S[a],p)*c[b]
                for k,p in enumerate(S) if k not in (a,b)]
    # This integral map has kernel exactly the real span of the two columns.
    W=[image(c) for c in A]
    assert [image(c) for c in C]==[[3*x for x in w] for w in W]
    cost=max(sum(abs(c[i]) for c in C) for i in range(n))
    assert cost<=4
    minors=[(-1)**j*determinant(W[:j]+W[j+1:]) for j in range(n-1)]
    assert all(minors) and len(set(map(abs,minors)))==n-1
    return {'normalized_signed_minors':primitive(minors),'scale':str(Q(cost,3))}

def choice(S):
    for h,k in [(0,1),(1,0),(1,1),(1,-1)]:
        Y=[h*x+k*y for x,y in S]
        R=[(a+1)%3-1 for a in Y]
        p=[tuple(s)+(r,) for s,r in zip(S,R)]+[(0,0,-3)]
        for e in singles(p):
            f=next(singles(quotient(p,e)),None)
            if f:
                return h,k,Y,R,e,f

def applicable(S):
    if max(abs(y) for x,y in S)<=3:
        return 'short dependence'
    for v,g in events(S).items():
        if len(g)==1:
            return 'ordinary direction'
        if sum(gcd(*e[-1])%3==0 for e in g)==1:
            return 'ternary singleton'
    return 'exploratory'

def certificate(S):
    n=len(S)
    assert n>=3 and all(len(p)==2 and all(type(x) is int for x in p) for p in S)
    assert all(any(p) for p in S) and len({tuple(p) for p in S}|{tuple(-x for x in p) for p in S})==2*n
    assert any(det(a,b) for a,b in combinations(S,2))
    B=[tuple(int(i==j) for i in range(n)) for j in range(n)]
    H=[tuple(3*x for x in col) for col in B]
    status=applicable(S)
    event=next(singles(S),None)
    if event:
        A=group(B,event)
        C=group(H,event)
        moves=[event[:3]]
        slope=None
    else:
        hit=choice(S)
        if not hit:
            assert status=='exploratory'
            return None
        h,k,Y,R,e,f=hit
        A=group(group(B+[tuple((r-a)//3 for r,a in zip(R,Y))],e),f)
        C=group(group(H+[tuple(R)],e),f)
        moves=[e[:3],f[:3]]
        slope=(h,k)
    return dict(test=status,form=slope,moves=moves,integer_columns=A,
                triple_columns=C,**verify(S,A,C))

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('file')
    args=parser.parse_args()
    with open(args.file) as f:
        S=json.load(f)
    print(json.dumps(certificate(S),indent=2))
