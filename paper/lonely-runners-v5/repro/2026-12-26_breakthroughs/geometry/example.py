"""Explicit 48-dimensional instance beyond both previous direction tests.

Use --json to return the Gale rows, original and new column lists, and the
two coefficient certificates. Only the Python standard library is required.
"""
from collections import Counter
from math import gcd
from itertools import combinations
import json
import sys

def det(A):
    # Integer fraction-free elimination. Columns may be supplied as rows.
    A=[list(row) for row in A]
    d=len(A)
    assert all(len(row)==d for row in A)
    den=sgn=1
    for j in range(d-1):
        i=next((i for i in range(j,d) if A[i][j]),None)
        if i is None:return 0
        if j!=i:
            A[i],A[j]=A[j],A[i]
            sgn=-sgn
        for i in range(j+1,d):
            for k in range(j+1,d):
                t=A[i][k]*A[j][j]-A[i][j]*A[j][k]
                assert t%den==0
                A[i][k]=t//den
        den=A[j][j]
    return sgn*A[-1][-1]

def sign(x,y):
    return (x,y) if y>0 or (y==0 and x>0) else (-x,-y)

def check_directions(P):
    plain=Counter()
    ternary=Counter()
    for i,(x,y) in enumerate(P):
        for j,(u,v) in enumerate(P[:i+1]):
            for s in ([0] if i==j else [1,-1]):
                a,b=sign(x+s*u,y+s*v)
                t=gcd(a,b)
                plain[a//t,b//t]+=1
                if t%3==0:ternary[a//t,b//t]+=1
    assert sum(plain.values())==len(P)**2
    assert min(plain.values())>=2 and min(ternary.values())>=2

def certificate():
    reps=[(1,0),(1,1),(2,0),(2,1),(2,2),(3,0),(3,1),(3,2),
          (3,3),(4,1),(4,2),(4,3),(5,0),(5,1),(5,2),(5,4)]
    S={sign(s*x,t*y) for a,b in reps for x,y in [(a,b),(b,a)] for s in [1,-1] for t in [1,-1]}
    P=[(1,0),(0,1)]+sorted(S-{(1,0),(0,1)})
    n=len(P);d=n-2
    assert n==50 and {(5,0),(0,5)}<=S
    # The hull is the square [-5,5]^2 with each corner clipped at |x|+|y|=9.
    K={sign(x,y) for x in range(-5,6) for y in range(-5,6) if abs(x)+abs(y)<=9 and (x or y)}
    corners={sign(s*x,t*y) for x,y in [(4,5),(5,4)] for s in [1,-1] for t in [1,-1]}
    assert corners<=S<=K and len(K-S)==8
    check_directions(P)
    a,c,b=(5,4),(5,2),(-4,5)
    q=lambda p:(p[0]+p[1]+1)%3-1
    f=lambda p:100*p[0]+p[1]
    V=P+[(-x,-y) for x,y in P]
    assert len(set(map(f,V)))==2*n
    assert max(V,key=f)==a and q(a)==0
    assert max([p for p in V if q(p)],key=f)==c and q(c)==q(b)==1
    assert gcd(4*(a[0]+c[0])-b[0],4*(a[1]+c[1])-b[1])==1
    U=[[-p[0] for p in P[2:]],[-p[1] for p in P[2:]]]+[[int(i==j) for j in range(d)] for i in range(d)]
    def image(v):
        return [sum(s*t for s,t in zip(v,r)) for r in zip(*U)]
    assert all(image(v)==[0]*d for v in zip(*P))
    R=[q(p) for p in P]
    T=[(q(p)-sum(p))//3 for p in P]
    E=[];F=[]
    for j,p in enumerate(P):
        if p==a:continue
        e=[int(k==j)-int(p==c and r==a) for k,r in enumerate(P)]
        E.append([z+int(p==b)*t for z,t in zip(e,T)])
        F.append([3*z+int(p==b)*t for z,t in zip(e,R)])
    W=[image(v) for v in E]
    assert [image(v) for v in F]==[[3*z for z in v] for v in W]
    assert max(sum(abs(k) for k in row) for row in zip(*F))==4
    minors=[(-1)**i*det(W[:i]+W[i+1:]) for i in range(d+1)]
    assert all(minors) and len(set(map(abs,minors)))==d+1
    return dict(gale_rows=P,original_columns=U,strong_columns=W,integer_coefficients=E,
                triple_coefficients=F,signed_minors=minors)

if __name__=='__main__':
    assert __debug__
    data=certificate()
    if '--json' in sys.argv:print(json.dumps(data))
    else:print('Dimension 48, height 5, holes 8, both singleton tests fail, 49 distinct nonzero absolute minors verified')
