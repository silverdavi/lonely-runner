"""Audit specific shifted claims by counting labels and verifying a disjoint
packing in the actual finite instance. No root decomposition or density input."""
from simple import baseline, new_rules, allrows, here, validate, gcd, bisect_right
from scheduler import select, part
from fractions import Fraction as Q

def check(n,h,J,rules):
    N=n+h
    assert N<10**9
    # Direct enumeration over scales d in the positive range of each rule.
    options=[]
    for i,(T,g,H,_,_) in enumerate(rules):
        last=sorted(v*j for v in H for j in J[:g])[g-1]
        for d in range(1+N//last,1+N//T):
            if gcd(d,210)!=1:continue
            labels=tuple(d*v for v in H)
            profit=g-sum(bisect_right(J,N//c) for c in labels)
            if profit>0:options.append((profit,labels,i,d))
    chosen=select(options)[1]
    part.cache_clear()
    # Check the witness only. Add full rule savings on used labels and
    # ordinary savings elsewhere, with no need to charge opportunity costs.
    taken=set()
    saved=0
    for _,labels,i,d in sorted(chosen):
        T,g,H,E,I=rules[i]
        assert gcd(d,210)==1 and d*T<=N and labels==tuple(d*v for v in H)
        assert taken.isdisjoint(labels)
        taken.update(labels)
        saved+=len(E)-len(I)
    plain=sum(bisect_right(J,N//c) for c in range(1,N//J[0]+1)
              if gcd(c,210)==1 and c not in taken)
    print("n",n,"helpers",len(chosen),"saved",saved,"ordinary",plain,
          "total",saved+plain,"radius",Q(1,N+1))
    assert plain+saved>=h

if __name__=="__main__":
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    rules=allrows()+list(new_rules(here.parent/"shifted/rules.txt"))
    for r in rules:validate(*r)
    J=baseline()
    for n,h in [(474,6),(10000,113),(100000,1136),(1000000,11369),
                (1787820,20316),
                (10000000,113689),(100000000,1136967),(500000000,5684811)]:
        check(n,h,J,rules)
    print("PASS")

