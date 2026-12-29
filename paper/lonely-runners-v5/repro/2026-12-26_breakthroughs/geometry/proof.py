"""Determinant-free hole test. All computations are exact, using Python integers."""
from collections import defaultdict
from functools import lru_cache
from math import gcd
import sys

@lru_cache(None)
def visible(n,L):
    """Least number coprime to n among L consecutive integers."""
    count=sum(gcd(i,n)==1 for i in range(L))
    ans=count
    for i in range(n-1):
        count+=int(gcd(i+L,n)==1)-int(gcd(i,n)==1)
        ans=min(ans,count)
    return ans

def hole_floor(H,vertical,t):
    total=0
    for y in range(1-H,H):
        n=4*t-y
        if (n%3==0)!=vertical:continue
        L=H-abs(y)
        total+=visible(n,L if vertical else L//3)
    return total

def hull(points):
    def chain(points):
        out=[]
        for c in points:
            while len(out)>1:
                x,y=out[-2];s,t=out[-1];i,j=c
                if (s-x)*(j-y)>(t-y)*(i-x):break
                out.pop()
            out.append(c)
        return out
    v=sorted(set(points+[(-x,-y) for x,y in points]))
    return chain(v)[:-1]+chain(v[::-1])[:-1]

def inside(points,H):
    """Integral points (x,y) in the symmetric hull of half the input."""
    V=hull(points)
    for y in range(-H,H+1):
        lo,hi=-1000,1000
        for (x,a),(z,b) in zip(V,V[1:]+V[:1]):
            k=(b-a)*x+(z-x)*(2*y-a)
            if b>a:hi=min(hi,k//(2*(b-a)))
            if b<a:lo=max(lo,-(-k//(2*(b-a))))
        for x in range(lo,hi+1):yield x,y

def sign(x,y):
    return (x,y) if y>0 or (y==0 and x>=0) else (-x,-y)

def direction(x,y):
    g=gcd(x,y)
    return sign(x//g,y//g)

class Case:
    def __init__(self,H,s,x,y,limit):
        self.H=H
        self.limit=limit
        j,k=(0,1) if H%3==0 else (H,-s)
        if (j*x+k*y)%3==2:j,k=-j,-k
        self.q=(j,k)
        X=s+x
        t=H+y
        self.X=X,t
        self.a=s,H
        self.b=x,y
        self.triangle=[(H,0),(2*s,2*H),(2*x,2*y)]
        def forbidden(i,l):
            m=(j*i+k*l)%3
            if m==0:return False
            if m==2:i,l=-i,-l
            return abs(l)>y or gcd(4*X-i,4*t-l)==1
        self.bad=forbidden

    def over(self,extra):
        count=0
        for x,y in inside(self.triangle+extra,self.H):
            if (y>0 or (not y and x>0)) and self.bad(x,y):
                count+=1
                if count>self.limit:return True
        return False

    def points(self):
        out=[self.a,self.b]
        s,H=self.a
        for y in range(H+1):
            cut=s*y//H
            for segment in [range(cut,-321,-1),range(cut+1,321)]:
                for x in segment:
                    if not y and x<=0:continue
                    if self.bad(x,y):continue
                    if self.over([(2*x,2*y)]):break
                    if (x,y) not in out and (-x,-y) not in out:
                        out.append((x,y))
        return out

def cases(H,limit):
    """Enumerate the exposed anchor and the extreme signed off-line row."""
    vertical=(H%3==0)
    viable=[y for y in range(H+1) if (not vertical or y%3) and hole_floor(H,vertical,H+y)<=limit]
    if not viable:return
    for s in range(H//2+1):
        j,k=(0,1) if vertical else (H,-s)
        for y in viable:
            for x in range(-320,321):
                if (j*x+k*y)%3==0:continue
                if gcd(4*s+3*x,4*H+3*y)==1:continue
                c=Case(H,s,x,y,limit)
                if not c.over([]):yield c

def solve(c):
    P=c.points()
    j,k=c.q
    X,Y=c.X
    def project(i,x,y):
        if i==0:return 3*X,3*Y
        t=(j*x+k*y+1)%3-1
        return x-t*X,y-t*Y
    Q=[project(i,x,y) for i,(x,y) in enumerate(P)]
    groups=defaultdict(list)
    for label,L in [(0,P),(2,Q)]:
        for u,(x,y) in enumerate(L):
            for w,(a,b) in enumerate(L[:u+1]):
                for e in ([0] if w==u else [1,-1]):
                    i,l=x+e*a,y+e*b
                    if not (i or l):continue
                    d=direction(i,l)
                    mask=1<<u|1<<w
                    groups[label,d].append(mask)
                    if label==0 and gcd(i,l)%3==0:
                        groups[1,d].append(mask)
    lists=sorted(groups.values(),key=len)
    seen=set()
    def go(m):
        if m in seen:return
        seen.add(m)
        best=None
        for g in lists:
            if best is not None and len(g)>len(best):break
            if sum(m&x==x for x in g)!=1:continue
            if len(g)==1:return
            best=[x for x in g if m&x!=x]
        if best is None:
            for h in [lambda x,y:x,lambda x,y:x-y]:
                candidates=[1<<i for i,(x,y) in enumerate(P) if abs(h(x,y))>=c.H]
                if not any(m&x for x in candidates):
                    best=candidates
                    break
        if best is None:
            raise AssertionError(('unresolved',c.a,c.b,[p for i,p in enumerate(P) if m>>i&1]))
        for x in best:go(m|x)
    go(3)
    return len(P),len(seen)

def run(limit):
    assert __debug__ and 0<=limit<=30
    for H in range(4,128):
        done=[solve(c) for c in cases(H,limit)]
        if done:print('height',H,'cases',len(done),'max pool',max(n for n,t in done),'states',sum(t for n,t in done),flush=True)
    print('Passed through',limit,'missing pairs')
if __name__=='__main__':
    run(int(sys.argv[1]))
