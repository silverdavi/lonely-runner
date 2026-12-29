"""Exact local and product bounds for the norm lemma. Python >=3.9."""
from fractions import Fraction as F
from collections import deque
from math import isqrt,prod
import sys
assert __debug__
Q=10**10
P=47
def prime_list(N):
    A=bytearray(b'\x01')*(N+1)
    for p in range(2,isqrt(N)+1):
        if A[p]:A[p*p::p]=bytes((N-p*p)//p+1)
    return [i for i in range(2,N+1) if A[i]]
def floor_root(n,k):
    x=1<<((n.bit_length()+k-1)//k)
    while True:
        y=((k-1)*x+n//(x**(k-1)))//k
        if y>=x:return x
        x=y
def scaled_power(x,a,b):
    n=x**a
    return floor_root((Q**b*n.numerator)//n.denominator,b)
def upper_power(x,a,b):
    return F(1+scaled_power(x,a,b),Q)
def bellman(p,q,N):
    # J=(rho^|i-j|), rho=p^(-1/q).  All costs scaled by Q^2 N^q.
    m=scaled_power(F(1,p),1,q)
    assert m**q*p<=Q**q<(m+1)**q*p
    ell=m*Q*N**(q-2)
    c=(Q-m-1)**2
    # Lower bound for c*(x^2-x^q) in cells [i/N,(i+1)/N].
    pow2=N**(q-2)
    def pot(j):return c*j*j*(pow2-j**(q-2))
    # Increasing x queries, slopes inserted in decreasing order.
    hull=deque()
    v=0
    for i in range(1,N+1):
        a,b=-2*ell*i,v+min(pot(i-1),pot(i))+ell*i*i
        while len(hull)>=2:
            a0,b0=hull[-2]; a1,b1=hull[-1]
            if (b1-b0)*(a1-a)<(b-b1)*(a0-a1):break
            hull.pop()
        hull.append((a,b))
        while len(hull)>=2 and hull[0][0]*i+hull[0][1]>=hull[1][0]*i+hull[1][1]:
            hull.popleft()
        V=ell*i*i+hull[0][0]*i+hull[0][1]
        assert V>=v
        v=V
    if N<=300:
        ds=[0]
        for i in range(1,N+1):
            ds.append(min(ds[j]+min(pot(j),pot(j+1))+ell*(i-j-1)**2 for j in range(i)))
        assert ds[-1]==v
    A=F(c,Q**2);B=F(2*v,Q**2*N**q)
    alpha=F(2,q)
    # (1-1/p)^(2/q) (1-rho^2) / ((A/alpha)^alpha (B/(1-alpha))^(1-alpha))
    z=(F((p-1),p)**2*(1-F(m,Q)**2)**q)/((A/alpha)**2*(B/(1-alpha))**(q-2))
    return upper_power(z,1,q)
def shell(primes):
    # For T>=4096 use cumulative majorant 1 + 0.18(t-1).
    P19=prod(F(p-1,p) for p in primes if p<=19)
    assert P19+F(256,100000)<=F(18,100)
    total=0; ds=[]
    for t in range(1,100001):
        if all(t%p for p in primes if p<=P):
            total+=1
            assert 100*(total-1)<=18*(t-1)
            if t<=4096:
                ds.append(t)
                if t>1:
                    upper=sum(min(F(1,d),upper_power(F(25,d*t),1,2)) for d in ds)
                    assert upper<=1,(t,float(upper))
    x=F(322,100); s=a=F(1)
    for k in range(1,22):
        a*=x/k;s+=a
    assert s>25
    assert F(5,64)*(1-F(36,100))+F(18,100)*(2+x)<1
def tail(primes,q,N):
    # solve in z=t^(1/q). threshold at t=1/2
    D=10**7
    half=floor_root(D**q//2,q)
    while half**q*2>D**q:half-=1
    assert half**q*2<=D**q<(half+1)**q*2
    def good(a,p):
        return p*a**q*(D**(q-2)-a**(q-2))**q>(D**q-a**q)**(q-1)
    assert good(half,P+1) and good(half+1,P+1)
    cost=0
    for p in primes:
        if p<=P:continue
        if p>N:break
        lo=0;hi=half
        while lo+1<hi:
            mi=(lo+hi)//2
            if good(mi,p):hi=mi
            else:lo=mi
        assert good(hi,p)
        cost+=2*hi**(2*q-2)
    # for p>N the cutoff 5/(4p) works. Use decreasing integral by residue mod 210.
    a=F(5,4)
    z=upper_power(a/N,q-2,q)
    assert a*(1-z)**q>1
    beyond=F(48,210)*2*upper_power(a,2*q-2,q)*upper_power(F(1,N-210),q-2,q)*q/(q-2)
    return F(cost,D**(2*q-2))+beyond
def main():
    M=100000
    primes=prime_list(M)
    shell(primes)
    print("Weighted shell bound verified.",flush=True)
    mesh=int(sys.argv[1]) if len(sys.argv)>1 else 15000
    for q in map(int,sys.argv[2:] or [4,5,6,8,10]):
        loss=tail(primes,q,M)
        assert loss<1
        bs=[bellman(p,q,mesh) for p in primes if 2<p<=P]
        bound={4:4480,5:2838,6:2253,7:1953,8:1770,9:1648,10:1559,12:1441}
        if mesh==35000 and q in bound:
            assert 1000*prod(bs)<bound[q]*(1-loss)
        print(q,mesh,"loss",float(loss),"local",list(map(lambda x: round(float(x),7),bs)),"product",float(prod(bs)), "overall",float(prod(bs)/(1-loss)),flush=True)
if __name__=='__main__':main()
