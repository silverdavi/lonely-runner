"""Exact verifier for the random dyadic shifts on prefixes of valuation levels."""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations

assert __debug__
# row coefficients for K, S_{.5}, ..., S_{1.0}, and proposed bound.
table = [
    (0,0,0,0,2163,1761,6075,15512),
    (0,0,0,2300,1840,1498,4362,13194),
    (0,0,2584,1884,1507,1227,2798,10808),
    (0,2839,2034,1483,1186,966,1493,8508),
    (4045,0,2997,88,1041,847,982,7464),
]
ss=[F(i,10) for i in range(5,11)]
mu=[F(1,2)]+ss
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def cost(row,t):
    return (dot(row,mu)*t-row[-1]*t*t)/sum(row[:-1])
def I(x,y):
    def T(t):
        d=t-int(t+F(1,2))
        return (t*t-d*d)/2
    return T(x+y)-T(abs(x-y))
@lru_cache(None)
def vals(x,y):
    S=[I(s*x,y)+I(x,s*y) for s in ss]
    return [S[0]-2*I(x/2,y/2)]+S
def verify():
    M=F(6)
    for row in table:
        assert row[-1]>dot(row,[F(1,4)]+ss)+(F(5,8)*row[0]+F(sum(row[1:-1]),2))/M
    lines={(1,0,M),(0,1,F(0)),(1,-1,F(0))}
    for s in ss:
        for a,b in [(1,s),(s,1),(s,s) if s==F(1,2) else (1,s)]:
            for sign in [1,-1]:
                for j in range(-24,25):
                    if abs(j+F(1,2))<=(a+b)*M:lines.add((a,sign*b,j+F(1,2)))
    knots={g:set() for g in lines}
    for g,h in combinations(lines,2):
        a,b,c=g; d,e,f=h; det=a*e-b*d
        if not det:continue
        x=(c*e-b*f)/det; y=(a*f-c*d)/det
        if 0<=y<=x<=M:
            knots[g].add((x,y))
            knots[h].add((x,y))
    worst=[(0,None) for row in table]
    count=0
    for points in knots.values():
        p=sorted(points)
        for (x,y),(X,Y) in zip(p,p[1:]):
            dx=X-x;dy=Y-y
            for j,row in enumerate(table):
                v=dot(vals(x,y),row);V=dot(vals(X,Y),row)
                A=4*row[-1]*dx*dy;B=4*row[-1]*(x*dy+y*dx)+v-V;C=4*row[-1]*x*y-v
                ts=[0,1]
                if 0<-B<2*A:ts.append(-B/(2*A))
                for t in ts:
                    z=(A*t+B)*t+C
                    if z<0:
                        err=z/(4*(x+dx*t)*(y+dy*t))
                        if err<worst[j][0]:
                            worst[j]=(err,(float(x+t*dx),float(y+t*dy)))
                count+=1
    print('segments:',count,[(float(e),p) for e,p in worst])
    assert all(e==0 for e,p in worst)
# Each certificate gives delta, prefix lower and upper endpoints, C cutoff.
# Validate closed interval exclusions by concavity.
def consequences():
    for q,a,b,m in [
        (1135,19,58,62), (1162,19,58,61),(1188,19,58,60),
        (1200,19,57,59),(1250,20,55,57),(1300,22,53,54),
        (1350,24,50,50),
    ]:
        delta=F(q,10000)
        assert a<25
        for x in range(a,b):
            assert any(min(cost(row,F(y,100)) for y in (x,x+1))>delta for row in table[:-1])
        for x in range(b-a,m):
            assert any(min(cost(row,F(y,100)) for y in (x,x+1))>delta for row in table)
        print('delta <=',q,'/ 10000: l <',a,'/ 100, m >',m,'/ 100')

if __name__=="__main__":
    verify()
    consequences()
