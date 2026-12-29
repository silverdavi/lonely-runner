"""Exact checker for retained pairs with arithmetic height prices.
Use Python 3.9+ with assertions. Floating-point search is never invoked.
"""
from pathlib import Path
from fractions import Fraction as F
from math import gcd,lcm,isqrt
from functools import lru_cache
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'research_20261213'))
import discrete_mu5635 as old

assert __debug__
den=10**9
r=F(17,16)
N=old.maxn

def pairterms(n,v,w,h):
    t=old.factors([n,0,0,0,[],[],[],[],v,w,[]])
    for i,j,wt in h:
        key=F(2*j,n),F(2*i,n),True
        t[key]=t.get(key,F(0))+F(wt*i*j,2*n*n)
    return {k:z for k,z in t.items() if z}

def matrix(n,W):
    a=[[0]*(n+1) for _ in range(n+1)]
    for i,j,w in W:
        assert 1<=i<=j<=n and type(w)==int
        # Two times the rectangular price.
        a[i-1][j-1]+=w
        a[j-1][i-1]+=w
    for i in range(n-1,-1,-1):
        for j in range(n-1,-1,-1):
            a[i][j]+=a[i+1][j]+a[i][j+1]-a[i+1][j+1]
            assert a[i][j]>=0
    return a

def states(row,L=F(1128,1000)):
    n,M,E,(B,o),A,P,D,H,V,W,Z=row
    assert n>=2 and n%2==0 and M>0 and B>=0
    h=n//2
    assert len(D)==(h+1)*(h+2)//2 and len(P)==len(A)==n
    assert sum(P)==0 and all(i*P[i]>=sum(P[:i]) for i in range(1,n))
    for z in Z:
        for key,w in z:
            sig=old.sigdata[key]
            assert w>=0 and len(sig)<=N and old.dot(sig,sig)>0
    assert len(Z)==2 and sum(w for _,w in Z[0])+16*sum(w for _,w in Z[1])<=B
    W=matrix(n,W)
    H=matrix(n,H)
    assert all(A[b]+H[a][b]>=0 for b in range(n) for a in range(b+1))
    R=F(sum(A),n)-sum(w for _,w in V)
    assert R>=0
    q=[F(0),F(0)]
    for tests,k,w,z in old.virtual_laws(row):
        q[k]+=4*w/z
    t=q[1].denominator
    A=A+[0]
    P=P+[0]
    def idx(i,j):return j*(j+1)//2+i
    pairs=[(i,j) for j in range(n+1) for i in range(j+1)]
    base={(i,j):2*t*(o+A[i]+A[j]+P[i]-D[idx(i//2,j//2)])+t*H[i][j]
             -2*q[1].numerator*(i==n) for i,j in pairs}
    count=0
    for i,j in pairs:
        for u,v in pairs[:idx(i,j)+1]:
            a,b=sorted((i,j,u,v))[:2]
            c=base[i,j]+base[u,v]+2*t*(W[i][u]+W[i][v]+W[j][u]+W[j][v])
            c+=4*t*D[idx(min(a,h),min(b,h))]
            assert c>=4*t*den*int(max(i,u)<n),(i,j,u,v,c)
            count+=1
    assert 0<E[0]<E[1]<=den*L and L<=F(113,100)
    # 4.58 * 1.13^(3/2) / (3 * 4096) < .00046
    assert F(458,100)**2*L**3 < (F(46,100000)*3*4096)**2
    cost=F(46,100000)*sum(w for _,w in Z[1])
    margins=[]
    for t in E:
        m=F(t,den)
        slack=(1-L+m)*den-o-m*R-m*m*B-(L-m)*q[0]-cost
        margins.append(slack/den)
        assert slack>0,("endpoint",m,slack)
    return count,margins

def taildata(atoms):
    # Returns baseline, inverse-linear coefficient, half-grid remainder terms.
    z=sum(atoms.values())
    e=F(0)
    terms=[]
    for (u,v,k),c in atoms.items():
        a=(1/u+1/v)/2
        if k:
            if c<0:e-=2*c*a
        else:
            terms.append((a*abs(c),abs(c)/(4*u*v)))
    return z,e,terms

def fulltaildata(row):
    n,M,E,_,A,P,D,H,V,W,Z=row
    u=taildata(pairterms(n,[],W,H))
    b=old.fulltail([n,M,E,None,None,None,None,[],V,[],[]],1,0,[F(0),F(0)])
    a=sum(w*(1+z/8) for tests,k,w,z in old.virtual_laws(row))
    return u[0]+a,u[1]+b-a,u[2]

@lru_cache(maxsize=30000)
def scales(X,D):
    s=10**9
    m=isqrt(isqrt(isqrt((s**8*D)//X)))
    return F(m,s),F(m+1,s)

def grouped_tail(atoms):
    # In each orientation, condition on the second displacement and
    # combine its interval densities before estimating the grid discrepancy.
    from collections import defaultdict
    bands=defaultdict(lambda:defaultdict(F))
    cost=F(0)
    req=F(1)
    for (u,v,k),c in atoms.items():
        for a,b in [(u,v),(v,u)]:
            bands[a,k][b]+=c/(2*a*b)
            if k:req=max(req,b/a)
    base=F(0)
    co=defaultdict(F)
    for (a,k),values in bands.items():
        s=sum(values.values())
        last=F(0)
        for b in sorted(values):
            t=(b-last)*s
            base+=max(0,-t if k else t)
            co[a]+=t
            # For x/y below req, the subtracted center may or may not occur.
            cost+=max(t,-2*t) if k else abs(t)
            s-=values[b]
            last=b
        assert s==0
    return cost,req,base+sum(max(0,-t) for t in co.values())

def tailcheck(row,atoms,T):
    B=row[3][0]
    data=taildata(atoms),fulltaildata(row)
    R=[r**(j+1) for j in range(N)]+[None]
    def prep(v):
        # min(a/X,b*R/X**2), switch at a/b <= R/X
        z,e,pairs=v
        pairs=sorted(pairs,key=lambda t:t[0]/t[1])
        from itertools import accumulate
        from bisect import bisect_right
        marks=[a/b for a,b in pairs]
        p=list(accumulate((a for a,b in pairs),initial=F(0)))
        q=list(accumulate((b for a,b in pairs),initial=F(0)))
        def error(M,f):
            i=len(marks) if f is None else bisect_right(marks,f/M)
            return z+(e+p[i]+(0 if f is None else (q[-1]-q[i])*f/M))/M
        return error
    t0,t1=map(prep,data)
    # For both grids the two fractional quadratic remainders give 1/(4uvxy).
    # For the integer grid the leading deficit is nonzero.
    lead0=F(0)
    terms={}
    for (u,v,k),c in atoms.items():
        if k:
            lead0-=c/u
            terms[v/u]=terms.get(v/u,F(0))-c/(2*u)
    cost,req,high=grouped_tail(atoms)
    zbase=sum(atoms.values())
    err=sum(abs(c)/(4*u*v) for (u,v,k),c in atoms.items())
    def cutoff(j):
        f=R[j]
        a,b=[max(t[j:j+2]) for t in T]
        if f is not None:
            lo=r**j
            lead=lead0/2+sum(c*min(1/t,f if c>0 else lo) for t,c in terms.items())
        def enough(M):
            e=min(t0(M,f),t1(M,f),zbase+(high if r**j>=req else cost)/M)
            if f is not None:e=min(e,zbase+max(0,lead+err*f/M)/M)
            return e+a+max(0,b)*scales(M,1)[1]<=B
        X=1
        while not enough(X):
            X*=2
            assert X<=2**16,('tail',j,X)
        l=X//2
        while X>l+1:
            mid=(l+X)//2
            if enough(mid):X=mid
            else:l=mid
        return X
    return cutoff

def knots(row):return [old.knots([z]) for z in row[-1]]

def verify(row,sector_range=None,verbose=False):
    n,M,E,(B,o),_,_,_,H,V,W,Z=row
    atoms=pairterms(n,V,W,H)
    T=knots(row)
    cutoff=tailcheck(row,atoms,T)
    U,S,G=old.make_terms(atoms)
    Q=[g for g in G if g[-1]>0]
    NEG=[g for g in G if g[-1]<0]
    @lru_cache(maxsize=24000)
    def value(X,Y,D):
        z=0
        UD=U*D
        for a,b,c,h in G:
            u=a*X+b*Y+c*D
            if u>UD:
                t=u//UD
                z+=h*t*(u-UD//2*(t+1))
        return z
    count=used=radial=0
    lower=min(F(1,1)/(u+v) for u,v,k in atoms)
    assert F(1,2**32)<lower<1
    assert B>=sum(w for _,w in Z[0])+16*sum(w for _,w in Z[1])
    # At x < lower, all atoms vanish and both ratio functions are bounded by their value at one.
    for j in (range(N+1) if sector_range is None else sector_range):
        top=r**j
        bot=top*r if j<N else None
        X=cutoff(j)
        def vertex(t,s):
            if s is None:return (t.numerator,0,t.denominator)
            return t.numerator*s.numerator,t.numerator*s.denominator,t.denominator*s.numerator
        def lineprices(t):
            if j==N:return 0,4*U*S*B,1
            a=T[0][j]+t*T[1][j]
            b=T[0][j+1]+t*T[1][j+1]
            slope=(b-a)/(r-1)
            A=-4*slope*U*S/top
            C=4*(B-a+slope-r*(r-1)*max(b-a,0)/8)*U*S
            d=lcm(A.denominator,C.denominator)
            return int(A*d),int(C*d),d
        lineprices=lru_cache(maxsize=1000)(lineprices)
        use_height=j<N and (T[1][j]!=0 or T[1][j+1]!=0)
        stack=[([vertex(lower,top),vertex(X,top),vertex(X,bot),vertex(lower,bot)],Q)]
        while stack:
            points,work=stack.pop()
            count+=1
            loss=[0]*len(points)
            high=[(0,None)]*len(points)
            left=[]
            for a,b,c,h in work:
                values=[a*x+b*y+c*t for x,y,t in points]
                lo=max(0,min(w//(U*t) for w,(_,_,t) in zip(values,points)))
                hi=max((w-1)//(U*t) for w,(_,_,t) in zip(values,points))
                if hi<=lo:continue
                left.append((a,b,c,h))
                mid=(lo+hi)//2
                line=(a,b,U*(mid+1)-c)
                for k,(w,(_,_,t)) in enumerate(zip(values,points)):
                    u=max(0,w//(U*t))
                    v=h*(u-mid)*(w-(U//2)*(u+mid+1)*t)
                    loss[k]+=v
                    if v>high[k][0]:high[k]=v,line
            L=[value(*p)-z for p,z in zip(points,loss)]
            if use_height:
                lower_scale=min(scales(x,t)[0] for x,y,t in points)
                upper_scale=max(scales(x,t)[1] for x,y,t in points)
                prices=(lineprices(lower_scale),lineprices(upper_scale))
            else:prices=(lineprices(F(0)),)
            for A,C,d in prices:
                for i,(x,y,t) in enumerate(points):
                    z,w,g=points[i-1]
                    p=L[i]*d
                    q=L[i-1]*d
                    a=x*(A*x+C*y)+p*t
                    c=z*(A*z+C*w)+q*g
                    if min(a,c)>=0:
                        b=2*A*x*z+C*(x*w+y*z)+q*t+p*g
                        if b>=0 or b*b<=4*a*c:continue
                    line=max(high[i],high[i-1],key=lambda e:e[0])[1]
                    if line is None:
                        # No support loss at the failing endpoints. Split on an
                        # interior knot of a concave summand, when present.
                        for aa,bb,cc,hh in NEG:
                            h=aa*x+bb*y+cc*t
                            f=aa*z+bb*w+cc*g
                            lo=max(0,min(h//(U*t),f//(U*g)))
                            hi=max((h-1)//(U*t),(f-1)//(U*g))
                            if hi>lo:
                                line=aa,bb,((hi+lo)//2+1)*U-cc
                                break
                    if line is None and use_height:
                        xx=[F(x,t) for x,y,t in points]
                        if (max(xx)-min(xx))*10**6>min(xx):
                            mid=(min(xx)+max(xx))/2
                            line=mid.denominator,0,mid.numerator
                            radial+=1
                    if line is None:
                        raise AssertionError(("failed edge",j,points[i-1],points[i]))
                    P,R=old.cut(points,line)
                    stack.extend([(P,left),(R,left)])
                    break
                else:continue
                break
            else:
                used+=len(points)*len(prices)
        if verbose:print('sector',j,X,count,used,radial,flush=True)
    return count,used,radial

def table_check():
    from prices564 import table
    first=old.prices[0].copy()
    assert first[2][0]==old.den*54//100
    first[2]=[first[2][0],611*old.den//1000]
    old.state_tests([first],F(128,1000),allrows=False)
    left=F(first[2][1],old.den)
    for row in table:
        assert left==F(row[2][0],den)
        count,margins=states(row)
        left=F(row[2][1],den)
        print("retained",row[2],count,[int(10**6*z) for z in margins],flush=True)
    assert left==F(1128,1000)
    return first,table

def run():
    first,table=table_check()
    if sys.argv[1:]==['states']:return
    jobs=sys.argv[1:] or range(len(table)+1)
    for i in map(int,jobs):
        assert 0<=i<=len(table)
        if i==0:s=old.verify(first)
        else:s=verify(table[i-1])
        print("pair check",i,s,flush=True)

if __name__=="__main__":run()
