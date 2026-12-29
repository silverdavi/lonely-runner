from classify import events, solve, combinations, gcd
from functools import lru_cache

def equations(a,b):
    M=[]
    for i,j in combinations(range(len(a)),2):
        p,q,r,s=a[i],b[j],a[j],b[i]
        def h(i,j):
            return p[i]*q[j]-r[i]*s[j]
        M.append([h(1,1),h(1,2)+h(2,1),h(2,2),h(0,0),h(0,1)+h(1,0),h(0,2)+h(2,0)])
    # eliminate quadratic columns
    for j in range(3):
        p=next((r for r in M if r[j]),None)
        if p is not None:
            M=[[p[j]*x-r[j]*y for x,y in zip(r,p)] for r in M if r is not p]
    for r in M:
        a,b,c=r[3:]
        g=gcd(a,b,c)
        if g:
            if next(i for i in r if i)<0:g=-g
            return (a//g,b//g,c//g)
    return None

def det(A):
    a,b,c=A
    return (a[0]*(b[1]*c[2]-b[2]*c[1])-a[1]*(b[0]*c[2]-b[2]*c[0])
            +a[2]*(b[0]*c[1]-b[1]*c[0]))

def first(A):
    return next((r for r in A if any(r)),None)

@lru_cache(None)
def factors(m):
    return [i for i in range(1,abs(m)+1) if m%i==0]

def pencil(a,b):
    def combine(t,q=1):
        return tuple(tuple(q*x+t*y for x,y in zip(u,v)) for u,v in zip(a,b))
    c0=det(a)
    c3=det(b)
    S=det(combine(1))
    T=det(combine(-1))
    c=[c0,(S-T)//2-c3,(S+T)//2-c0,c3]
    if not any(c):return None
    ans=set()
    while not c[0]:c.pop(0)
    while not c[-1]:c.pop()
    for i in factors(c[0]):
        for j in factors(c[-1]):
            for v in (-i,i):
                if det(combine(v,j))==0:
                    eq=first(combine(v,j))
                    if eq is None:return None
                    ans.add(eq)
    return ans

def reduce(rows,z):
    a,b,c=z
    if not b and not c:return True
    if c:
        def sub(f):
            u,v,w=f
            return (c*u-a*w,c*v-b*w)
    else:
        def sub(f):
            u,v,w=f
            return (b*u-a*v,b*w)
    p=tuple(tuple(sub(f) for f in row) for row in rows)
    if any(not any(any(y) for y in a) for a in events(p)):return True
    return solve(p) in ('univariate','axes')

@lru_cache(None)
def bisolve(rows):
    labels=list(events(rows))
    count=0
    checked=set()
    for i,a in enumerate(labels):
        cuts=set()
        for j,b in enumerate(labels):
            if i==j:continue
            h=equations(a,b)
            if h is not None:
                cuts.add(h)
                continue
            R=pencil(a,b)
            if R is None:break
            cuts.update(R)
        else:
            if not all(reduce(rows,h) for h in cuts-checked):continue
            checked.update(cuts)
            count+=1
            if count==2:return True
    return False

