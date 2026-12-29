"""Exact nonnegative primitive heights with no immediate singleton."""
from math import gcd
from collections import Counter
import sys

def rows(total, n=7, lower=0, pref=()):
    if n==1:
        h=pref+(total,)
        if total<lower or gcd(*h)!=1:return
        m=Counter(h)
        if m[0]**2+sum(n*(n-1)//2 for a,n in m.items() if a)!=1:
            yield h
        return
    for a in range(lower,total//n+1):
        yield from rows(total-a,n-1,a,pref+(a,))

if __name__=='__main__':
    for i in range(int(sys.argv[2]) if len(sys.argv)>2 else 32,int(sys.argv[1])+1):
        for p in rows(i):
            print('P',*p)
