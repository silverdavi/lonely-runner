"""Derive all limiting and effective bounds using integer or rational arithmetic."""
from contextlib import redirect_stdout
from io import StringIO
import previous
from scheduler import (Q, BASE, D, THIN, blocks, events, signed, intervals,
                       saving, correction, smooth, ceil, menu_data, read_patterns,
                       jumps, density, prove_cells, bisect_right)

from previous import residues
from scheduler import PRIMES as previous_primes
from latecheck import allrows,sieve,density_late
from collections import Counter

LIMIT = 12500000
ALPHA = Q(73211147893530786441171097063377192100295648202057143489922974390754775513052132643811474819127164703866546001298897956016765453905706037381996393426655943306683,
          6517935165426792171575784084093116702224697420869420684659105362631810478452171342563257112491471788957020934651162034039724078762109088521516844359447360000000000)

def prepared():
    patterns = read_patterns(extended=True)
    menu = menu_data(patterns)
    B = max(t for t, _, _ in menu)
    J = jumps(menu, B)
    R = allrows()
    return J, density(J, B), R, intervals(R,J)


def certificate(d,J,opts):
 choices=[]
 for k,(alpha,error) in opts.items():
    a=alpha
    for j,v in enumerate(J,1):
        a+=BASE/v
        gap=(d+1)*a-1
        if gap>0:choices.append((ceil((error+D*j)/gap),k,j))
 return min(choices)

def threshold(d,cap,J,terms):
 weights=Counter(dict(terms))
 weights.update(J)
 values=sorted((v,w)for v,w in weights.items()if w)
 h=1;last=0
 p,q=d.numerator,d.denominator
 while h<cap:
    N=(p*h+q-1)//q+h
    n=0
    for v,w in values:
        if v>N:break
        x=N//v
        n+=w*(48*(x//210)+residues[x%210])
    if n<h:last=h
    h=max(n,h)+1
 stop=ceil(d*(last+1))
 start=1 if not last else next((x for x in range(ceil(d*last),stop)
                                  if saving(x+last,J,terms)>=last),stop)
 return last,start

def pairs(R,J):
    for i,(t,g,H,E,I) in enumerate(R):
        if i<8 or H[0]==1:
            continue
        p,q,r = H
        assert r==p*q and t//r<J[0]
        assert all(v%r!=0 for v in E)
        shared = [v for v in I if v%r==0]
        assert len(shared)==1 and shared[0]%2==1
        v = shared[0]
        if i<17:
            assert I[v]==(1,4-q)
        if i==17:
            assert I[v]==(1,Q(-35,2))
        for h in (p,q):
            deleted = [x for x in E if x%h==0]
            supplies = {x:phase for x,phase in I.items() if x%h==0}
            assert len(deleted)-len(supplies)==bisect_right(J,t//h)
            for x in deleted:
                prove_cells(x,supplies)
        print('paired row',i,'helpers',p,q,'shared',v,'gain',g)


def main():
    with redirect_stdout(StringIO()):
        previous.main()
    J,core,R,W = prepared()
    assert len(J)==341 and len(R)==44
    assert min(t for t,g,H,E,I in R)==624
    assert previous.UPPER==D==Q(53,35)
    assert all(all(previous.strip(h,previous_primes)==1 for h in H)
               for _,_,H,_,_ in R[:31])
    print('Ordinary jumps',len(J),'density',core)
    pairs(R,J)
    for row in W:
        if row[2]>=25:
            print('new window',row)
    main_windows=[row for row in W if row[2]<31]
    pieces=sieve(W,31)
    extra=density_late(pieces)
    print('additional intervals',len(pieces),'additional density',extra)
    for limit in [1000,100000,1000000,LIMIT]:
        diff=events(main_windows,limit)
        a=core+correction(diff)
        alpha=a+extra
        print('limit',limit,'scales',len(smooth(limit)),'jumps',len(diff),
              'main reciprocal',float(1/a-1),'combined reciprocal',float(1/alpha-1),flush=True)
        if limit==100000:
            assert alpha>Q(10,891)
        if limit==1000000:
            assert alpha>Q(100,8903)
    assert len(diff)==24476
    assert alpha==ALPHA and alpha>Q(10000,890293)>Q(100,8903)>Q(10,891)
    print('alpha',alpha)
    print('liminf at least',alpha/(1-alpha),'reciprocal',float(1/alpha-1))
    tail=correction(events(main_windows,1))*(1/THIN-sum(Q(1,m) for m in smooth(LIMIT)))
    upper=alpha+tail
    print('main scale tail with late rule sieve fixed',float(tail),'reciprocal cap',float(1/upper-1))
    assert 1/upper-1>Q(88029,1000)
    terms=signed(diff,200000000)
    for n in [474,10**4,10**5,10**6,10**7,10**8]:
        h=n
        while True:
            N=n+h
            value=saving(N,J,terms)+late_count(N,pieces)
            if value>=h:break
            h=value
        print('n',n,'saving',h,'radius',Q(1,n+h+1))
    print('PASS')


def late_count(N,pieces):
    from math import gcd
    return sum(1 for x,y,i,ban in pieces
               for c in range(N//y+1,N//x+1)
               if gcd(c,210)==1 and all(c%e for e in ban))


if __name__=='__main__':
    main()
