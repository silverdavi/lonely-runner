"""Verify the primorial bounds in Proposition 3.1 using integers."""
from math import isqrt
from fractions import Fraction as Q

assert __debug__
sieve = bytearray([1])*140001
for p in range(2,isqrt(len(sieve)-1)+1):
    if sieve[p]:
        for t in range(p*p,len(sieve),p):
            sieve[t] = 0
primes = [p for p in range(2,len(sieve)) if sieve[p]]
def evaluate(exponent, count, omitted, bound):
    D, F, lim = 1, 1, 10**exponent
    for i, p in enumerate(primes):
        if p*D>lim:
            assert (i,p) == (count,omitted)
            assert D*bound.denominator < bound.numerator*F
            print("10 to the power",exponent,"uses",i,"primes. Next prime",p,"ratio below",bound)
            return
        D *= p
        F *= p-1
    raise ValueError("Increase sieve size")
evaluate(21,16,59,Q("7.4"))
evaluate(1800,578,4229,Q("15.2"))
evaluate(60000,12884,138497,Q("21.5"))
# For odd powers in the expansion of log((1+x)/(1-x)), bound the
# positive tail by a geometric series.
def logbounds(a):
    x=(a-1)/(a+1)
    s=2*sum(x**j/j for j in range(1,18,2))
    return s,s+2*x**19/(19*(1-x*x))
hi=logbounds(Q(2))[1]
lo=logbounds(Q(4,3))[0]
assert 4*hi*Q("7.4")/160<lo/2
assert 4*hi*Q("15.2")/160<Q(".30") and 4*hi*Q("21.5")/200<Q(".30")
assert 1-hi-6*hi/isqrt(2500000)>Q(".30")
