"""New rational shifted phase prescriptions and exact densities."""
from pathlib import Path
from math import prod,gcd
from fractions import Fraction as Q
from bisect import bisect_right
from functools import cache
import sys
HERE=Path(__file__).resolve().parent
BASE_DIR=HERE.parent/'baseline'
sys.path.insert(0,str(BASE_DIR/'packing'))
sys.path.insert(0,str(BASE_DIR/'shifted'))
from ceiling import generate,integrate,setup,BASE,ALPHA
from latecheck import sieve
from verify import LIMIT
from geometry import gaps
from previous import strip,prove_cells,jumps,read_patterns,menu_data,count
from scheduler import intervals


def cards():
    for line in (HERE/'rules.txt').read_text().splitlines():
        t,erase,*ins=line.split('|')
        deleted=list(map(int,erase.split(',')))
        assert len(set(deleted))==len(deleted)
        E=set(deleted)
        I={}
        for group in ins:
            coeff,values=group.split(':')
            a,b=coeff.split(',')
            for v in map(int,values.split(',')):
                assert v>0 and v not in E and v not in I
                I[v]=(int(a),Q(b))
                if v%2==0:E.add(v)
        T=int(t)
        assert max(E)==2*T and all(v>0 and v%4==0 for v in E)
        for q in E:prove_cells(q,I)
        H=tuple(sorted({strip(v,(2,3,5,7)) for v in E|I.keys()}))
        yield T,len(E)-len(I),H,E,I


@cache
def inputs(verbose=False):
    J,core,old,W,P=setup()
    R=old+list(cards())
    for i,(T,g,H,E,I) in enumerate(R[len(old):],len(old)):
        assert H[0]==1 and all(h in P for h in H[1:])
        for h in H:
            e={v//h for v in E if strip(v,(2,3,5,7))==h}
            installed={v//h:a for v,a in I.items()if strip(v,(2,3,5,7))==h}
            if h>1:
                assert len(e)-len(installed)==bisect_right(J,T//h)
                for q in e:prove_cells(q,installed)
            elif verbose:
                print('row',i,'T',T,'g',g,'labels',H,'unassisted gaps',list(gaps(e,installed)))
    windows=intervals(R,J)
    assert [w for w in windows if w[2]<44]==W
    assert min(x[0]for x in windows)==624
    return J,core,R,W,P,windows


def calculate(M,finite=False):
    J,core,R,W,P,Wnew=inputs()
    Y=624*(M+1)
    assert 1<=M<=LIMIT
    scales=generate(P,M)
    theta=prod(Q(p-1,p) for p in P)
    first=[row for row in W if row[2]<31]
    late=Q()
    for x,y,i,ban in sieve(W):
        assert all(strip(d,P)==1 for d in ban)
        for m in scales:
            if m*x<Y and all(m%d for d in ban):
                late+=1/(m*x)-1/min(m*y,Q(Y))
    prior=integrate(scales,first,Y)+late
    D=[]
    now=integrate(scales,Wnew,Y,emit=D)
    assert now>=prior
    a=ALPHA+BASE*theta*(now-prior)
    print('cutoff',M,'Y',Y,'new rows',len(R)-44)
    print('alpha',a)
    print('ratio',a/(1-a),'reciprocal',float(1/a-1))
    print('pure truncation reciprocal',float(1/(core+BASE*theta*now)-1))
    if M>=1000:assert a>Q(1,89)
    if M>=25000:assert a>Q(25,2224)
    if M==1000000:assert Q(87953913,10**6)<1/a-1<Q(8795392,100000)
    if finite:examples(J,P,Y,D)
    print('PASS',flush=True)
    return a


def examples(J,P,Y,D):
    # At N<Y every possible placement appears in the optimized portion.
    from itertools import accumulate
    idx=jumps(menu_data(read_patterns(extended=True)),Y)
    assert idx[:min(len(idx),len(J))]==J[:min(len(idx),len(J))]
    mod=210*prod(P)
    roots=list(accumulate((gcd(b,mod)==1 for b in range(1,Y//624+1)),initial=0))
    def savings(N):
        assert N<Y
        return count(N,idx)+sum(d*roots[N//v] for d,v in D if v<=N)
    for n,last in [(474,6),(10**4,113),(10**5,1134),(10**6,11361),(10**7,113601),
                   (10**8,1136053),(5*10**8,5680240)]:
        h=n//85+20
        if n+h>=Y:break
        while True:
            s=savings(n+h)
            if s>=h:break
            h=s
        assert h>=last
        print('n',n,'saving',h,'radius',Q(1,n+h+1))


if __name__=='__main__':
    assert __debug__
    inputs(True)
    for M in map(int,sys.argv[1:] or [1000,25000,1000000]):
        calculate(M,True)
