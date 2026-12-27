"""Examine the exact gaps before installing each new shared velocity."""
from previous import Q
from latecheck import allrows
def gaps(E,I):
    for q in sorted(E):
        for k in (1,3):
            pieces=[]
            for v,(a,b) in I.items():
                m,r=divmod(4*v,q)
                if not r and (m*k+a)%4==0:
                    pieces.append((Q(-4-b,m),Q(4-b,m)))
            right=-1
            for x,y in sorted(pieces):
                if right>=1:
                    break
                if x>right:
                    yield q,k,right,min(1,x)
                right=max(right,y)
            if right<1:
                yield q,k,right,1

def main():
    for i,(t,g,H,E,I) in enumerate(allrows()):
        if i<25:continue
        p,q,d=H
        (shared,)= [v for v in I if v%d==0]
        print('row',i,'budget',t,'shared velocity',shared,'b',I[shared][1])
        for h in (p,q):
            deleted={v//h for v in E if v%h==0}
            phases={v//h:z for v,z in I.items() if v%h==0 and v!=shared}
            (gap,)=list(gaps(deleted,phases))
            threshold=max(deleted)//2
            print(' label',h,'threshold',threshold,'saving',len(deleted)-len(phases),
                  'gap',*gap)
            if i>=31:
                assert gap[0]==12 and gap[2:]==(Q(121,126),1)
                assert threshold==168 and len(deleted)-len(phases)==3
                assert abs(phases[27][1])==Q(65,14)
                assert abs(phases[189][1])==Q(1,2)
                assert t==168*q and shared==3*p*q and I[shared]==(1,4-q)
                assert q-8<=p*Q(121,126)
    print('PASS')
if __name__=='__main__':
    main()
