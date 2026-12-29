"""Ceiling for the 78 rules and current full-label model."""
from certificate import *

def run(M=130000):
    J,core,R,P,old,win=problem()
    scales=generate(P,M)
    theta=prod(Q(p-1,p)for p in P)
    s=integrate([1],win)
    I=integrate(scales,win)
    A=core+BASE*theta*I
    U=A+BASE*(1-theta*sum(Q(1,m)for m in scales))*s
    a=next(Q(line.split()[1])for line in reversed((HERE/'certificate.txt').read_text().splitlines()) if line.startswith('alpha '))
    print('M',M,'underestimate reciprocal',float(1/A-1))
    print('ceiling',U)
    print('ceiling reciprocal',float(1/U-1))
    print('remaining relative increase at most, percent',float(100*(U-a)/a/(1-U)))
    assert U>=a
    print('PASS')

if __name__=='__main__':
    assert __debug__
    run(*map(int,sys.argv[1:]))
