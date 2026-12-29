"""Exact incremental density relative to the previous million-scale construction."""
from pathlib import Path
import sys
from math import prod
HERE=Path(__file__).resolve().parent
BASE_DIR=HERE.parent/'shifted'
sys.path.insert(0,str(BASE_DIR))
from proof import inputs,integrate,generate,intervals,bisect_right,BASE,Q,strip,prove_cells,gaps
from functools import cache
PRIOR=next(Q(row.split()[1])for row in reversed((BASE_DIR/'proof.txt').read_text().splitlines())if row.startswith('alpha '))

def added():
    for line in (HERE/'rules.txt').read_text().splitlines():
        t,erase,*ins=line.split('|')
        deleted=list(map(int,erase.split(',')))
        assert len(set(deleted))==len(deleted)
        E=set(deleted)
        I={}
        for group in ins:
            coeff,values=group.split(':')
            a,b=coeff.split(',')
            for v in map(int,values.split(',')):
                assert v>0 and v not in E and v not in I
                I[v]=(int(a),Q(b))
                if v%2==0:E.add(v)
        T=int(t)
        assert max(E)==2*T and all(v>0 and v%4==0 for v in E)
        for q in E:prove_cells(q,I)
        H=tuple(sorted({strip(v,(2,3,5,7)) for v in E|I.keys()}))
        yield T,len(E)-len(I),H,E,I

@cache
def problem(verbose=False):
    J,core,R,W,P,old=inputs()
    assert len(R)==68
    rows=R+list(added())
    for i,(T,g,H,E,I)in enumerate(rows[68:],68):
        assert H[0]==1 and all(p in P for p in H[1:])
        for p in H:
            e={v//p for v in E if strip(v,(2,3,5,7))==p}
            ins={v//p:ab for v,ab in I.items()if strip(v,(2,3,5,7))==p}
            if p>1:
                for q in e:prove_cells(q,ins)
                assert len(e)-len(ins)==bisect_right(J,T//p)
            elif verbose:
                print('row',i,'T',T,'g',g,'labels',H,'principal gaps',list(gaps(e,ins)))
    win=intervals(rows,J)
    assert [w for w in win if w[2]<68]==old
    assert min(w[0]for w in win)==624
    return J,core,rows,P,old,win

def calculated(M):
    J,core,rows,P,old,win=problem(True)
    assert 1<=M<=10**6
    Y=624*(M+1)
    scales=generate(P,M)
    delta=integrate(scales,win,Y)-integrate(scales,old,Y)
    a=PRIOR+BASE*prod(Q(p-1,p)for p in P)*delta
    assert a>PRIOR
    print('cutoff',M)
    print('alpha',a)
    print('reciprocal',float(1/a-1),'gain',float(a-PRIOR))
    if M>=10000:assert 1/a-1<Q(8794,100)
    print('PASS',flush=True)
    return a
if __name__=='__main__':
    assert __debug__
    for M in map(int,sys.argv[1:]or [1000,10000,200000]):calculated(M)
