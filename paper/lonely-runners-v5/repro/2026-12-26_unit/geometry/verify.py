"""Exact inventories for the one-parameter families. Run via check.sh."""
from itertools import product
from math import gcd
from pathlib import Path
import subprocess
from concurrent.futures import ThreadPoolExecutor
import sys

assert __debug__
families = [
    (1,0,1,1),
    (1,0,1,1,1,2),
    (1,0,1,1,2,1),
    (1,0,1,1,2,2),
    (1,0,2,0,2,1),
    (1,1,1,2,2,2),
]

def parse(filename, family):
    d=len(family)//2
    target = {(a,b,c,e) for a,b,c,e in product(range(8),repeat=4)
              if a+b+c+e==7 and min(b,c)>0 and (e>0)==(d==3)}
    profiles=set()
    remaining=nodes=count=0
    for line in filename.read_text().splitlines():
        words=line.split()
        group=tuple(map(int,words[1:5]))
        if words[0]=='P':
            assert not remaining and len(words)==11
            assert words[5::2]==['states','polys','candidates']
            target.remove(group)
            current=group
            nodes+=int(words[6])
            remaining=int(words[10])
            count+=remaining
            continue
        assert len(words)==7 and words[0]=='R' and group==current
        a,b=map(int,words[-2:])
        assert min(a,b)>0 and gcd(a,b)==1
        remaining-=1
        values=[0]+[x*b+y*a for x,y in zip(family[::2],family[1::2])]
        h=tuple(v for v,m in zip(values,group) for _ in range(m))
        g=gcd(*h)
        profiles.add(tuple(y//g for y in h))
    assert not target and not remaining and len(profiles)==count
    print('family',*family,'nodes',nodes,'candidates',count,flush=True)
    return profiles

def slopecheck(folder,profiles):
    inp=''.join('P '+' '.join(map(str,h))+'\n' for h in sorted(profiles))
    path=folder/'slopes.log'
    with path.open('w') as f:
        subprocess.run([str(folder/'residual')],input=inp,text=True,stdout=f,check=True)
    total=0
    for line in path.read_text().splitlines():
        w=line.split()
        assert len(w)==8 and w[0:2]==['P','7'] and w[5]=='0'
        h=tuple(map(int,w[2].strip(',').split(',')))
        profiles.remove(h)
        total+=int(w[3])
    assert not profiles
    print('residual states',total,'survivors 0',flush=True)

def generate(job):
    i, fam = job
    path=folder/f'pencil{i}.log'
    with path.open('w') as f:
        subprocess.run([str(folder/'pencil')]+([] if not i else list(map(str,fam))),stdout=f,check=True)
    return path

if __name__=='__main__':
    assert len(sys.argv)==2
    folder=Path(sys.argv[1]).resolve()
    profiles=set()
    with ThreadPoolExecutor(max_workers=2) as workers:
        for path,fam in zip(workers.map(generate,enumerate(families)),families):
            profiles.update(parse(path,fam))
    print('distinct profiles',len(profiles),'max sum',max(map(sum,profiles)),'max height',max(map(max,profiles)),flush=True)
    slopecheck(folder,profiles)
