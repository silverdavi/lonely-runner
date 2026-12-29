"""Replay one further cutoff and count individual n directly."""
from certificate import *
from proof import count,jumps,read_patterns,menu_data,gcd
from itertools import accumulate
def run():
    M=1000000
    J,core,rows,P,old,win=problem()
    Y=624*(M+1)
    scales=generate(P,M)
    d=[]
    value=integrate(scales,win,Y,emit=d)
    base=next(Q(row.split()[1])for row in reversed((BASE_DIR/'proof.txt').read_text().splitlines())if row.startswith('alpha '))
    from verify import ALPHA
    from latecheck import sieve
    late=Q()
    for x,y,i,ban in sieve([w for w in old if w[2]<44]):
        assert all(strip(e,P)==1 for e in ban)
        for m in scales:
            if m*x<Y and all(m%e for e in ban):
                late+=1/(m*x)-1/min(m*y,Q(Y))
    prior=integrate(scales,[w for w in old if w[2]<31],Y)+late
    a=ALPHA+BASE*prod(Q(p-1,p)for p in P)*(value-prior)
    assert a>base and 1/a-1<Q(87936,1000)
    print('cutoff',M)
    print('alpha',a)
    print('reciprocal',float(1/a-1))
    idx=jumps(menu_data(read_patterns(extended=True)),Y)
    assert idx[:len(J)]==J
    mod=210*prod(P)
    roots=list(accumulate((gcd(i,mod)==1 for i in range(1,M+1)),initial=0))
    def savings(N):
        assert N<Y
        return count(N,idx)+sum(w*roots[N//v]for w,v in d if v<=N)
    for n,prior in [(474,6),(10**4,113),(10**5,1136),(10**6,11369),(10**7,113689),(10**8,1136967),(5*10**8,5684811)]:
        h=n//85+20
        while (s:=savings(n+h))<h:h=s
        assert h>=prior
        print('n',n,'h',h,'gamma',Q(1,n+h+1))
    print('PASS')
if __name__=='__main__':
    assert __debug__
    run()
