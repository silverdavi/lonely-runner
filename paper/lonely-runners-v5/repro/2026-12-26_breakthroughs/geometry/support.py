from itertools import combinations
import z3 as Z
import math
from collections import defaultdict
import sys

class Solver:
 def __init__(self,Y,zero):
  self.o=Z.SolverFor("QF_LRA")
  self.Y=Y
  lo={j:Z.Real('l'+str(j)) for j in Y}
  hi={j:Z.Real('h'+str(j)) for j in Y}
  self.x={j:(lo[j],hi[j]) for j in Y}
  self.shadow={j:((j+1)//3,(j+1)%3-1) for j in Y}
  self.x[-1]=(Z.RealVal(0),Z.RealVal(0))
  self.shadow[-1]=(-1,3)
  self.aux=0
  self.V=[-1]+list(Y)
  self.a=Z.Real('A') if zero else Z.RealVal(0)
  if zero:self.o.add(self.a>0)
  self.o.add(lo[Y[0]]==0)
  self.o.add(Z.Or([t!=0 for t in [self.a]+list(lo.values())+list(hi.values())]))
  for j in Y:self.o.add(lo[j]<=hi[j])
  self.witness=[]
 def extreme(self,L,sgn):
  if len(L)==1:return L[0]
  self.aux+=1
  z=Z.Real('e'+str(self.aux))
  self.o.add(*[sgn*(z-x)>=0 for x in L],Z.Or(*[z==x for x in L]))
  return z
 def tie(self,L,sgn):
  if len(L)<=1:return Z.BoolVal(False)
  if len(L)==2:return L[0]==L[1]
  z=self.extreme(L,sgn)
  return Z.PbGe([(z==x,1) for x in L],2)
 def boundaries(self,xy):
  levels=defaultdict(list)
  for j,l,u in xy:
   if j<0:j,l,u=-j,-u,-l
   levels[j].append((l,u))
   if not j:levels[j].append((-u,-l))
  levels[0].append((-self.a,self.a))
  M=[];m=[];last=None
  for h,r in sorted(levels.items()):
   lo=self.extreme([s[0] for s in r],-1)
   hi=self.extreme([s[1] for s in r],1)
   if last is not None:
    a,b,c=last
    M.append((hi-b)/(h-a))
    m.append((lo-c)/(h-a))
   last=h,lo,hi
  return Z.And(self.tie(M,1),self.tie(m,-1))
 def card(self):
  return self.boundaries([(j,*self.x[j]) for j in self.Y])
 def classes(self):
  G=defaultdict(list)
  for i in self.V:
   for j in [None]+[t for t in self.V if t>i]:
    for s in ([0] if j is None else [-1,1]):
     a,b=self.shadow[i]
     l,h=self.x[i]
     if j!=None:
      c,d=self.shadow[j]
      a+=s*c;b+=s*d
      y,z=self.x[j]
      l+=y if s==1 else -z
      h+=z if s==1 else -y
     else:
      l=l-self.a;h=h+self.a
     g=math.gcd(a,b)
     if g==0:continue
     if a<0 or (a==0 and b<0):l,h=-h,-l;a,b=-a,-b
     G[a//g,b//g].append((l/g,h/g))
  return G
 def next(self,a,b,x):
  z=[(a*r-b*t,(a*t+b*r),self.x[i]) for i,(t,r) in self.shadow.items()]
  D=a*a+b*b
  return self.boundaries([(h,l-j*x/D,u-j*x/D) for h,j,(l,u) in z])
 def add(self,p,G):
  a,b=p
  for s in [-1,1]:
   L=[v[int(s==1)] for v in G]
   X=self.extreme(L,s)
   tie=Z.PbGe([(X==x,1) for x in L],2) if len(L)>=2 else Z.BoolVal(False)
   self.o.add(tie if b==0 else Z.Or(tie,self.next(a,b,X)))
 def fail(self):
  self.o.add(self.card())
  d=self.classes()
  for p in sorted(d,key=lambda p:(max(abs(p[0]*r-p[1]*t) for t,r in self.shadow.values()),len(d[p]))):
   self.add(p,d[p])
   ans=self.o.check()
   if ans==Z.unsat:return None
   if ans!=Z.sat:raise RuntimeError(ans)
  m=self.o.model()
  return [(j,str(m.eval(l)),str(m.eval(u))) for j,(l,u) in self.x.items()]+[str(m.eval(self.a))]
def run():
 # These tests are optional and independent of the missing-pair proof.
 n=4
 total=0
 for k in range(1,n+1):
  for p in combinations(range(1,n),k-1):
   Y=p+(n,)
   if math.gcd(*Y)!=1:continue
   for zero in [False,True]:
    T=Solver(Y,zero)
    s=T.fail()
    if s is not None:raise RuntimeError((Y,zero,s))
    total+=1
 print("Height four, all",total,"support cases unsatisfiable")
if __name__=="__main__":
 run()
