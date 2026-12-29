"""Exact rational bounds in FINITE_ENDPOINT.md, with no floating point tests."""
from fractions import Fraction as F
from math import factorial, isqrt, prod

if not __debug__:
    raise RuntimeError("assertions required")


def exp_upper(x):
    assert 0 < x < 6
    return sum(x**j/factorial(j) for j in range(31))+2*x**31/factorial(31)


def exp_lower(x):
    return sum(x**j/factorial(j) for j in range(31))


primes = [p for p in range(2, 50001) if all(p%i for i in range(2, isqrt(p)+1))]
assert exp_lower(F('2.31')) > 10
assert exp_upper(F(5))**2 < 50000
assert prod(F(p,p-1) for p in primes) < 21
assert 60000*F('2.31')/10/50000 < F('.28')
assert 21*exp_upper(F('.28')) < 28
assert F('.30') > 3*F(28)/750
print("Intermediate range up to 10^20000 passed")

# Round each factor upwards at six decimal places.
num = den = 1
for p in primes:
    if p>500:
        break
    z = (p-1)**500
    num *= 10**6 + ((p**500-z)*10**6+p*z-1)//(p*z)
    den *= 10**6
assert exp_upper(F(3))*num*10**87 < den*11**500
print("Exceptional totient ratios below 10^-87 N")

assert exp_lower(F('.694'))>2
assert 4*F('.694')==F('2.776')
assert 3*F('.694') < F('2.776')
assert F('.305')*750 > 11*F('2.776')*exp_upper(F('2.01'))
assert F('.305')*F('.325')*750 > F('.675')*11*F('2.776')*exp_upper(F('2.01')/F('1.6'))
assert (1-F(2)/F('2.01'))>F(1,1000)
assert F('1.6')*2/2 < 2 and F('1.6')*3/3 < 2
assert F('1.6')*(F('.65')*5+1)<2*4
assert F('.65')*F('1.515') + F('.01')*F('.325')/F('.675')<1
assert F('.99')*F('.9')>F('.515') and F('.9')<2*F('.505')
print("Weighted lift and private interval margins passed")

M,T,b = 10**67,10**80,F(1,10**84)
assert exp_upper(F(4))*(1+68*F('2.31'))<10000
assert exp_lower(F(5))**2>10000
assert F(10**62,factorial(62)) < F(1,10**10)
assert 2*M**61*1350*10**12 < 10**10000
assert F('.01')*((F(1,10000)-F(1,10**10))/11)-F(1,10**12)>F(8,10**8)
assert 1+2*81*F('2.31')<400
assert 8*T**3*1350 < 10**20000
assert F(3*M,T)+F(10**40*400**6,M)<F(1,10**11)
assert 3*b*M*1350+F(1,10**11)<F(8,10**10)/exp_upper(F('2.01'))
print("Bonferroni, finite divisor errors and contraction passed")

# Weighted zero labels change at z=m,m/2,m-.65Q. Also test each open cell.
from math import gcd
cases = 0
for q in range(2, 81):
    ms = [m for m in range(1,4*q+1) if gcd(m,q)==1]
    cuts = sorted({0,60*q} | {z for m in ms for z in (20*m,10*m,20*m-13*q) if 0<z<60*q})
    for z in [2*v for v in cuts]+[a+b for a,b in zip(cuts,cuts[1:])]:
        weight5 = sum(8 if 40*m<2*z else 5 for m in ms
                      if 40*m>z and (m<2*q or 40*m-z<26*q))
        assert weight5*(2*q-1)<=20*q*(q-1)
        cases += 1
print('Weighted cost transition tests',cases)
