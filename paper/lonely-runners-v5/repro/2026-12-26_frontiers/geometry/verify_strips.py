"""Check coverage of the strip profiles in the normalized transcript."""
from collections import Counter
from itertools import combinations_with_replacement as multisets
from math import gcd
from pathlib import Path
import sys

def profiles(M,N):
    for n in range(4,N+1):
        for y in multisets(range(M+1),n):
            if y[-1]!=M or gcd(*y)!=1:continue
            c=Counter(y)
            horizontal=c[0]**2+sum(c[b]*(c[b]-1)//2 for b in range(1,M+1))
            if horizontal==1:continue
            yield ''.join(map(str,y))

def verify(path,M,N):
    seen=set()
    nodes=0
    for line in Path(path).read_text().splitlines():
        word,n,y,total,leaves,solutions,peak=line.split()
        assert word=='P' and int(n)==len(y)
        assert y not in seen and int(solutions)==0
        seen.add(y)
        nodes+=int(total)
    assert seen==set(profiles(M,N))
    print('height',M,'through n',N,'profiles',len(seen),'nodes',nodes,'survivors 0')

if __name__=='__main__':
    assert __debug__ and len(sys.argv)==4
    verify(sys.argv[3],int(sys.argv[1]),int(sys.argv[2]))
