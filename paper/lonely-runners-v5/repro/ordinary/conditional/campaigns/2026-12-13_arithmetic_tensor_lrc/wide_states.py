"""Exact discrete check and interval reduction for wider angular states.

The numerical search is separate. No floating point is used in this file.
"""
from bisect import bisect_right
from fractions import Fraction as F
import sys
import check_height_prices as hv

assert __debug__
den = hv.den
old = hv.old
import discrete_mu564 as extra
assert old.maxn==extra.maxn
assert all(old.sigdata[j]==extra.sigdata[j] for j in set(old.sigdata)&set(extra.sigdata))
old.sigdata.update(extra.sigdata)


def dimensions(row):
    n, nodes = row[:2]
    assert type(n)==int and n>0
    assert all(type(j)==int for j in nodes)
    assert nodes[0]==0 and n in nodes and sorted(set(nodes))==nodes
    k = len(nodes)-1
    coarse = [i for i in nodes if i%2==0 and i//2 in nodes]
    assert coarse[-1]==nodes[-1]
    return n, nodes, k, coarse


def as_pair_row(row):
    n,nodes,k,coarse = dimensions(row)
    def translate(W):
        assert all(1<=i<=j<=k for i,j,w in W)
        return [(nodes[i],nodes[j],w) for i,j,w in W]
    _,_,E,pair,A,P,D,H,V,W,Z=row
    return [n,32,E,pair,A,P,D,translate(H),V,translate(W),Z]


def states(row,L=F(113,100)):
    n,nodes,k,coarse = dimensions(row)
    _,_,E,(B,o),A,P,D,H,V,W,Z = row
    assert all(type(x)==int for x in [*E,B,o,*A,*P,*D])
    assert len(A)==len(P)==k and B>=0
    h=len(coarse)-1
    assert len(D)==(h+1)*(h+2)//2
    pre=0
    for j in range(k):
        assert nodes[j]*P[j]>=pre
        pre+=(nodes[j+1]-nodes[j])*P[j]
    assert pre==0
    for z in Z:
        for key,w in z:
            sig=old.sigdata[key]
            assert w>=0 and len(sig)<=hv.N and old.dot(sig,sig)>0
    assert len(Z)==2 and sum(w for _,w in Z[0])+16*sum(w for _,w in Z[1])<=B
    H=hv.matrix(k,H)
    W=hv.matrix(k,W)
    assert all(A[b]+H[a][b]>=0 for b in range(k) for a in range(b+1))
    R=F(sum(p*(b-a) for p,a,b in zip(A,nodes,nodes[1:])),n)-sum(w for _,w in V)
    assert R>=0
    q=[F(0),F(0)]
    for tests,mode,w,z in old.virtual_laws(row):
        q[mode]+=4*w/z
    t=q[1].denominator
    A=A+[0]
    P=P+[0]
    def idx(i,j):return j*(j+1)//2+i
    src=[bisect_right(coarse,d)-1 for d in nodes]
    dst=[bisect_right(coarse,2*d)-1 for d in nodes]
    pairs=[(i,j) for j in range(k+1) for i in range(j+1)]
    base={(i,j):2*t*(o+A[i]+A[j]+P[i]-D[idx(src[i],src[j])])+t*H[i][j]
             -2*q[1].numerator*(nodes[i]>=n) for i,j in pairs}
    count=0
    for i,j in pairs:
        for u,v in pairs[:idx(i,j)+1]:
            a,b=sorted((i,j,u,v))[:2]
            c=base[i,j]+base[u,v]+2*t*(W[i][u]+W[i][v]+W[j][u]+W[j][v])
            c+=4*t*D[idx(dst[a],dst[b])]
            assert c>=4*t*den*int(max(nodes[i],nodes[u])<n),(i,j,u,v,c)
            count+=1
    assert 0<E[0]<E[1]<=den*L
    cost=F(46,100000)*sum(w for _,w in Z[1])
    assert F(458,100)**2*L**3 < (F(46,100000)*3*4096)**2
    margins=[]
    for z in E:
        m=F(z,den)
        slack=(1-L+m)*den-o-m*R-m*m*B-(L-m)*q[0]-cost
        margins.append(slack/den)
        assert slack>0,("endpoint",m,slack)
    return count,margins


def verify(row,sector_range=None,verbose=False):
    return hv.verify(as_pair_row(row),sector_range,verbose)
