#include <array>
#include <vector>
#include <iostream>
#include <cassert>
#include <set>
#include <algorithm>
#include <numeric>
#include <cstdlib>
using namespace std;
using J=__int128;
constexpr int N=6,L=7;
using Row=array<int,N>;
using Poly=array<int,L>;
struct Form{Row c{},t{};};
struct State{Poly w[64];};
vector<int> masks[7];
vector<Form> bad;
vector<vector<Form>> pairs;
int A,B,C,D;
int hh[4],kk[4];
long long nodes[7];
set<Poly> seen;
set<pair<int,int>> candidates;
int sig[64][7];
int evcount;
// Compute f wedge W by expansion in the first row. Only degree d minors
// of the input and degree d+1 minors of the output are used.
template<bool write>bool join(const State&r,const Form&f,State&out,int d){
 if(d==6)return false;
 bool nonzero=false;
 for(int m:masks[d+1]){
  Poly x{};
  for(int t=m;t;t&=t-1){
   int j=__builtin_ctz(t),z=sig[m][j];
   int a=f.c[j]*z,b=f.t[j]*z;
   if(!(a|b))continue;
   const Poly& p=r.w[m^(1<<j)];
   for(int i=0;i<=d;i++){x[i]+=a*p[i];x[i+1]+=b*p[i];}
  }
  if(write)out.w[m]=x;
  if(!nonzero)for(int k=0;k<=d+1;k++)if(x[k]){if(!write)return true;nonzero=true;break;}
 }
 return nonzero;
}
// Record a superset of positive rational specializations where rank drops.
// A single nonzero maximal minor suffices. A monomial has no positive roots.
void roots(const State&r,int d){
 int idx=-1,score=1000000000;
 for(int i:masks[d]){
  int l=0,h=d;
  const auto&x=r.w[i];while(l<=d&&!x[l])l++;
  if(l>d)continue;
  while(!x[h])h--;
  if(l==h)return;
  int sc=abs(x[l])+abs(x[h]);
  if(sc<score){idx=i;score=sc;}
 }
 assert(idx>=0);
 Poly p=r.w[idx];
 int l=0,h=d;
 while(!p[l])l++;while(!p[h])h--;
 int g=0;for(int z:p)g=gcd(g,z);
 if(p[h]<0)g=-g;
 bool allpos=true;for(int&x:p){x/=g;if(x<0)allpos=false;}
 if(allpos||!seen.insert(p).second)return;
 vector<int>u,v;
 for(int a=1;a<=abs(p[l]);a++)if(p[l]%a==0)u.push_back(a);
 for(int a=1;a<=p[h];a++)if(p[h]%a==0)v.push_back(a);
 for(int a:u)for(int b:v)if(gcd(a,b)==1){
  J z=0,f=1;
  for(int i=h;i>=l;i--){z=z*a+f*p[i];f*=b;}
  if(z==0)candidates.insert({a,b});
 }
}
// If a forbidden horizontal form is implied, a clean specialization must
// drop rank. Otherwise choose one event with no implied partner and enforce
// every possible choice of a partner in turn, even at exceptional parameters.
void dfs(const State&r,int d){
 nodes[d]++;
 State u;
 if(d==6){roots(r,d);return;}
 for(auto&f:bad)if(!join<false>(r,f,u,d)){roots(r,d);return;}
 for(int i=0;i<evcount;i++){
  bool ok=true;
  for(int j=0;j<evcount;j++)if(i!=j&&!join<false>(r,pairs[i][j],u,d)){ok=false;break;}
  if(!ok)continue;
  for(int j=0;j<evcount;j++)if(i!=j){
   if(!join<true>(r,pairs[i][j],u,d))abort();
   dfs(u,d+1);
  }
  return;
 }
 cerr<<"GENERIC SURVIVOR "<<A<<" "<<B<<" "<<C<<" "<<d<<endl;exit(2);
}
void run(){
 if(A*A+B*(B-1)/2+C*(C-1)/2+D*(D-1)/2==1)return;
 for(auto&z:nodes)z=0;
 seen.clear();candidates.clear();
 auto level=[](int i){return i<A?0:i<A+B?1:i<A+B+C?2:3;};
 auto get=[](int i,int j){return i!=A&&j==i-int(i>A);};
 vector<Row>ev;
 vector<int>h,k;
 bad.clear();
 for(int i=0;i<7;i++)for(int j=0;j<=i;j++)for(int s=i==j?0:-1;s<=1;s+=2){
  Row x{};for(int t=0;t<N;t++)x[t]=get(i,t)+s*get(j,t);
  int y=hh[level(i)]+s*hh[level(j)],z=kk[level(i)]+s*kk[level(j)];
  if(y==0&&z==0)bad.push_back({x,{}});
  else{ev.push_back(x);h.push_back(y);k.push_back(z);}
 }
 evcount=ev.size();pairs.assign(evcount,vector<Form>(evcount));
 for(int i=0;i<evcount;i++)for(int j=0;j<evcount;j++)for(int a=0;a<N;a++){
  pairs[i][j].c[a]=ev[i][a]*h[j]-ev[j][a]*h[i];
  pairs[i][j].t[a]=ev[i][a]*k[j]-ev[j][a]*k[i];
 }

 int first[4]={A-1,A,A+B,A+B+C},last[4]={A-1,A+B-1,A+B+C-1,6};
 auto slope=[&](int gap,int sign){
  Row v{};
  for(int j=0;j<N;j++){
   v[j]=get(sign>0?last[gap]:first[gap],j);
   if(gap>1)v[j]-=get(sign>0?first[gap-1]:last[gap-1],j);
   else if(A)v[j]+=sign*int(get(A-1,j));
  }
  return v;
 };
 auto equation=[&](int skip,int sign){
  Form f{};
  int u=skip==1?2:1,v=skip==3?2:3;
  Row x=slope(u,sign),y=slope(v,sign);
  for(int j=0;j<N;j++){
   f.c[j]=x[j]*(hh[v]-hh[v-1])-y[j]*(hh[u]-hh[u-1]);
   f.t[j]=x[j]*(kk[v]-kk[v-1])-y[j]*(kk[u]-kk[u-1]);
  }
  return f;
 };
 // Choose maximizing and minimizing pairs of adjacent gaps, indexed by
 // the omitted gap. Transverse reflection exchanges the two choices.
 for(int a=D?1:3;a<=3;a++)for(int b=D?1:3;b<=a;b++){
  State s{};s.w[0][0]=1;
  int d=0;
  Form f=equation(a,1),g=equation(b,-1);
  // A shared gap of zero slope-width would force the global maximum
  // and minimum to coincide. A repeated middle level can give rank one
  // symbolically for a pair of equal-length gaps, so allow d=1 as well.
  if(a==b){
   bool impossible=false;
   for(int k=1;k<=3;k++)if(k!=a && first[k]==last[k] &&
      (k==1?A==0:first[k-1]==last[k-1]))impossible=true;
   if(impossible)continue;
  }
  for(auto p:{f,g}){
   State u{};
   if(join<true>(s,p,u,d)){s=u;d++;}
  }
  if(d<1){cerr<<"LOW RANK "<<A<<" "<<B<<" "<<C<<" "<<D<<" "<<a<<" "<<b<<endl;exit(3);}
  dfs(s,d);
 }
 cout<<"P "<<A<<" "<<B<<" "<<C<<" "<<D<<" states "<<accumulate(nodes,nodes+7,0LL)<<" polys "<<seen.size()<<" candidates "<<candidates.size()<<endl;
 for(auto [a,b]:candidates)cout<<"R "<<A<<" "<<B<<" "<<C<<" "<<D<<" "<<a<<" "<<b<<"\n";
}
int main(int argc,char**argv){
 for(int m=0;m<64;m++){
  masks[__builtin_popcount(m)].push_back(m);
  for(int i=0;i<6;i++)sig[m][i]=__builtin_parity(m&((1<<i)-1))?-1:1;
 }

 assert(argc==1 || argc==7);
 if(argc==1){
  hh[1]=hh[2]=kk[2]=1;
  for(A=0;A<=5;A++)for(B=1;B<7-A;B++){C=7-A-B;D=0;run();}
 }else{
  for(int j=1;j<=3;j++){
   hh[j]=atoi(argv[2*j-1]);kk[j]=atoi(argv[2*j]);
   assert(hh[j]>=hh[j-1]&&kk[j]>=kk[j-1]);
   assert(hh[j]>hh[j-1]||kk[j]>kk[j-1]);
  }
  for(A=0;A<=4;A++)for(B=1;B<6-A;B++)for(C=1;C<7-A-B;C++){D=7-A-B-C;run();}
 }
}
