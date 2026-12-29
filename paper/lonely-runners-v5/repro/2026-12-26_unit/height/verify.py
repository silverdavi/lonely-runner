"""Verify exact output and coverage independently via gap coordinates."""
from collections import defaultdict
from hashlib import sha256
from math import gcd
import sys
if not __debug__:
    raise SystemExit('Run with assertions enabled')

def gaps(left, k=7, start=0, h=()):
    """A gap before k remaining entries costs k times its size."""
    if k==0:
        horizontal=sum(a==0 for a in h)
        horizontal+=sum((a==b)+(a+b==0) for i,a in enumerate(h) for b in h[:i])
        if horizontal!=1 and gcd(*h)==1:
            yield h
        return
    for delta in range(left//k+1):
        a=start+delta
        yield from gaps(left-k*delta,k-1,a,h+(a,))

def verify(upper,files):
    seen={}
    for file in files:
        with open(file) as stream:
            for line in stream:
                t=line.split()
                assert len(t)==8 and t[:2]==['P','7'],line
                p=tuple(map(int,t[2].rstrip(',').split(',')))
                assert len(p)==7 and p not in seen,p
                data=tuple(map(int,t[3:7]))
                assert min(data)>=0 and data[2]==0,(p,data)
                seen[p]=data
    expected=set(gaps(upper))
    assert seen.keys()==expected, (len(expected-seen.keys()),len(seen.keys()-expected))
    stats=defaultdict(lambda:[0]*4)
    digests=defaultdict(sha256)
    for p,z in sorted(seen.items()):
        h=sum(p)
        for i,x in enumerate([1,*z[:3]]):
            stats[h][i]+=x
        digests[h].update((' '.join(map(str,p+z))+'\n').encode())
    print('sum profiles nodes leaves survivors sha256(sorted profiles and counters)')
    for h in sorted(stats):
        print(h,*stats[h],digests[h].hexdigest())
    print('total',*[sum(xs) for xs in zip(*stats.values())])

if __name__=='__main__':
    verify(int(sys.argv[1]),sys.argv[2:])
