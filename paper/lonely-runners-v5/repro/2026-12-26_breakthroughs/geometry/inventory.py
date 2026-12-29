"""Validate the height-four profile transcripts, independently of their generation."""
from itertools import combinations_with_replacement
from math import gcd
from pathlib import Path
import sys

def eligible(y):
    if y[-1]!=4 or gcd(*y)!=1:return False
    if len(y)==11 and set(y)>={1,2,3,4}:return False
    # The all-distinct heights 1,2,3,4 are covered by the rational n<=6 proof.
    if y==(1,2,3,4):return False
    horizontal=y.count(0)**2+sum(y.count(j)*(y.count(j)-1)//2 for j in [1,2,3,4])
    return horizontal!=1

def wanted(n):
    return {''.join(map(str,y)) for y in combinations_with_replacement(range(5),n) if eligible(y)}

def check(path):
    rows={n:[] for n in range(4,12)}
    counts={n:0 for n in rows}
    for line in Path(path).read_text().splitlines():
        p,n,y,nodes,leaves,solutions,peak=line.split()
        n=int(n)
        assert p=='P' and len(y)==n and solutions=='0'
        rows[n].append(y)
        counts[n]+=int(nodes)
    for n in rows:
        assert len(rows[n])==len(set(rows[n])) and set(rows[n])==wanted(n)
        print('n',n,'profiles',len(rows[n]),'states',counts[n])

if __name__=='__main__':
    assert __debug__
    if len(sys.argv)==2 and sys.argv[1]=='--list':
        for y in sorted(wanted(11)):print(y)
    else:check('height4.txt')
