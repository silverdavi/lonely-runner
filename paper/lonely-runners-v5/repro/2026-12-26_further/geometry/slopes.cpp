// Exact weighted-slope elimination on a fixed profile of heights.
// Compile with -ftrapv for a checked guard against signed arithmetic overflow.
#include <iostream>
#include <cstdint>
#include <numeric>
#include <algorithm>
#include <vector>
#include <cassert>
#include <array>
#include <utility>
#include <unordered_set>
#include <chrono>
#include <cstdlib>
using namespace std;
using I=__int128;
using U=uint64_t;
using J=__int128;
constexpr int K=10,F=K*K,T=256;
int h[K],n,m; I lcm0;
using v=array<I,K>;
struct Form{int i,j,b;I w;};
Form f[F];
struct Ray{v q;unsigned mask;};
using Cone=vector<Ray>;
using Free=vector<v>;
long long nodes,leaves,sol,peak;
int maxR;
bool verbose=false;
I val(const v& q,int i){
 auto z=f[i];return (q[z.i]+z.b*q[z.j])*z.w;
}
v mix(const v& p,const v& q,I a,I b){
 v r={};J temp[K],g=0;
 for(int i=0;i<n;i++){
  J x=J(a)*p[i]+J(b)*q[i];temp[i]=x;
  if(x&&g!=1){if(x<0)x=-x;while(x){J z=g%x;g=x;x=z;}}
 }
 assert(g);
 for(int i=0;i<n;i++){
  J z=temp[i]/g;assert(z>=-(J(1)<<50)&&z<=(J(1)<<50));
  r[i]=I(z);
 }
 return r;
}
struct Node{
 vector<v> roots;
 vector<I> data;
 int u;
 int order[F],counts[F],rep[F];
 int columns;
 I* row(int j){return data.data()+j*u;}
 explicit Node(const Cone& R,const Free& L){
  u=int(R.size()+L.size());assert(u);
  data.resize(u*m);
  int num=0;
  int tbl[T];fill(tbl,tbl+T,-1);
  for(int i=0;i<m;i++){
   I *a=row(i);U hash=0;
   for(const v& r:L)*a++=val(r,i);
   for(const Ray& rr:R)*a++=val(rr.q,i);
   a=row(i);for(int k=0;k<u;k++)hash=hash*U(0x9e3779b97f4a7c15ULL)+U(a[k]);
   int b=(hash^(hash>>23)^(hash>>42))&(T-1);
   while(tbl[b]!=-1&&!equal(a,a+u,row(tbl[b])))b=(b+1)&(T-1);
   if(tbl[b]==-1){tbl[b]=i;order[num++]=i;counts[i]=0;}
   counts[tbl[b]]++;
  }
  columns=num;
 }
 // 0 means the two functionals are incomparable in the open cone.
 int cmp(int i,int j,int free){
  const I *x=row(i),*y=row(j);
  for(int b=0;b<free;b++)if(x[b]!=y[b])return 0;
  int t=0;
  for(int b=free;b<u;b++){
   if(x[b]>y[b]){if(t==-1)return 0;t=1;}
   else if(x[b]<y[b]){if(t==1)return 0;t=-1;}
  }
  assert(t);
  return t;
 }
};
void recurse(const Cone&,const Free&);
template<class T> void descend(const Cone& R,const Free& L,const I* a,const I* b,T step){
 Cone out;Free nl;
 auto d=[&](int i){return a[i]-b[i];};
 for(int j=0;j<int(L.size());j++)if(d(j)){
  const I scale=(d(j)<0?-d(j):d(j)),sign=d(j)<0?1:-1;
  for(int i=0;i<int(L.size());i++)if(i!=j){
   nl.push_back(d(i)?mix(L[i],L[j],scale,sign*d(i)):L[i]);
  }
  int k=L.size();out.reserve(R.size());
  for(auto &r:R){
   I t=d(k++);out.push_back({t?mix(r.q,L[j],scale,sign*t):r.q,r.mask});
  }
  if(!nl.empty()||!out.empty())step(out,nl);
  return;
 }
 vector<int> p,q;
 for(int i=0;i<(int)R.size();i++){
  auto z=d(int(L.size())+i);
  if(z>0)p.push_back(i);else if(z<0)q.push_back(i);else out.push_back(R[i]);
 }
 if(p.empty()||q.empty())return;
 for(int i:p)for(int j:q){
  unsigned both=R[i].mask|R[j].mask;bool ok=true;
  for(int k=0;k<int(R.size());k++)if(k!=i&&k!=j&&(R[k].mask&~both)==0){ok=false;break;}
  if(ok)out.push_back({mix(R[i].q,R[j].q,-d(L.size()+j),d(L.size()+i)),both});
 }
 if(!out.empty()||!L.empty())step(out,L);
}
void solution(const Cone& R,const Free& L){
 ++sol;
 if(verbose||sol<=5){
  cout<<"S";for(int j=0;j<n;j++)cout<<" "<<h[j];
  for(auto &r:R){cout<<" R";for(int j=0;j<n;j++)cout<<" "<<int64_t(r.q[j]);}
  for(auto &r:L){cout<<" L";for(int j=0;j<n;j++)cout<<" "<<int64_t(r[j]);}
  cout<<endl;
 }
}
void recurse(const Cone& R,const Free& L){
 ++nodes;maxR=max(maxR,int(R.size()));
 Node X(R,L);const int u=X.u,free=L.size();
 int *ord=X.order,N=X.columns;
 int count=0;
 for(int k=0;k<N;k++)if(X.counts[ord[k]]==1)swap(ord[k],ord[count++]);
 if(!count){solution(R,L);return;}
 if(u==1){leaves++;return;}
 int bound=N+1,cnt[2]={0,0},ends[2][F],at[F],alt[F][F];
 vector<pair<int,int>> pivots;
 for(int k=0;k<count;k++){
  int i=ord[k];bool top=true,low=true;int nk=0;
  for(int r=0;r<N;r++)if(r!=k){
   int j=ord[r];int t=X.cmp(i,j,free);
   if(!t)alt[k][nk++]=j;
   else if(r<count){if(t<0)top=false;else low=false;}
  }
  if(nk==0)return;
  at[k]=nk;
  if(top)ends[0][cnt[0]++]=k;
  if(low)ends[1][cnt[1]++]=k;
  if(nk<bound){bound=nk;pivots.clear();for(int j=0;j<nk;j++)pivots.emplace_back(i,alt[k][j]);}
  if(bound==1)break;
 }
 if(bound>1)for(int z=0;z<2;z++){
  int c=cnt[z];int num=c*(c-1)/2;
  if(num>=bound)continue;
  for(int a=0;a<c;a++){
   int k=ends[z][a];for(int j=0;j<at[k];j++)num+=X.counts[alt[k][j]]>=2;
  }
  if(num>=bound)continue;
  if(num==0)return;
  pivots.clear();bound=num;
  for(int a=0;a<c;a++){
   int k=ends[z][a];for(int j=0;j<at[k];j++)if(X.counts[alt[k][j]]>=2)pivots.emplace_back(ord[k],alt[k][j]);
   for(int b=0;b<a;b++)pivots.emplace_back(ord[k],ord[ends[z][b]]);
  }
 }

 vector<vector<I>> done;
 for(auto [i,j]:pivots){
  I *a=X.row(i),*b=X.row(j);
  vector<I> x(u),zeros(u);
  I g=0;int first=-1;
  for(int k=0;k<u;k++){
   x[k]=a[k]-b[k];if(!x[k])continue;
   if(first==-1)first=k;
   I c=x[k]<0?-x[k]:x[k];
   while(c){I r=g%c;g=c;c=r;}
  }
  assert(g && first>=0);if(x[first]<0)g=-g;
  for(auto& entry:x)entry/=g;
  if(find(done.begin(),done.end(),x)!=done.end())continue;
  if(pivots.size()>1)done.push_back(x);
  descend(R,L,x.data(),zeros.data(),recurse);
 }

}

struct Condition { v coeff; bool strict; };
I dot(const v& x,const v& y){
 I z=0;for(int i=0;i<n;i++)z+=x[i]*y[i];return z;
}
void start(const Cone& R,const Free& L,const vector<Condition>& cc,int i){
 if(i==int(cc.size())){recurse(R,L);return;}
 const auto &c=cc[i];
 vector<I>a,b;for(auto&r:L)a.push_back(dot(c.coeff,r));for(auto&r:R)a.push_back(dot(c.coeff,r.q));
 b.resize(a.size()+1);
 if(all_of(a.begin(),a.end(),[](I x){return x==0;})){
  if(!c.strict)start(R,L,cc,i+1);
  return;
 }
 auto next=[&](const Cone& RR,const Free& LL){start(RR,LL,cc,i+1);};
 if(c.strict){
  Cone T=R;T.push_back({v{},1u<<(n+i)});a.push_back(-1);
  descend(T,L,a.data(),b.data(),next);
 } else descend(R,L,a.data(),b.data(),next);
}
void bounds(const Cone& R,const Free& L){
 vector<v> hi,lo;
 int z=0;while(z<n&&!h[z])z++;
 int f0=-1,l0=z-1;
 for(int j=z;j<n;){
  int a=j;while(j<n&&h[j]==h[a])j++;
  int b=j-1;
  v t={},u={};t[b]=1;u[a]=1;
  if(f0>=0){t[f0]--;u[l0]--;}else if(l0>=0){t[l0]++;u[l0]--;}
  I w=lcm0/(h[a]-(f0>=0?h[f0]:0));
  for(int i=0;i<n;i++){t[i]*=w;u[i]*=-w;}
  hi.push_back(t);lo.push_back(u);f0=a;l0=b;
 }
 assert(hi.size()<=7);
 auto opts=[&](const vector<v>&f){
  vector<vector<Condition>> v0;
  for(unsigned mask=0;mask<1u<<f.size();mask++){
   if(__builtin_popcount(mask)<2)continue;
   int a=__builtin_ctz(mask);
   vector<Condition>cc;
   for(int i=0;i<(int)f.size();i++)if(i!=a){
    v v1={};for(int j=0;j<n;j++)v1[j]=f[a][j]-f[i][j];
    cc.push_back({v1,!(mask>>i&1)});
   }
   v0.push_back(cc);
  }
  return v0;
 };
 for(auto&a:opts(hi))for(auto&b:opts(lo)){
  vector<Condition>cc=a;cc.insert(cc.end(),b.begin(),b.end());
  stable_sort(cc.begin(),cc.end(),[](const auto&x,const auto&y){return x.strict<y.strict;});
  start(R,L,cc,0);
 }
}

void box(){
 assert(n==7);
 for(int x=1;x<128;x++){
   if(__builtin_popcount(x)<2)continue;
   int available=127^x;
   for(int y=available;y;y=(y-1)&available){
    if(__builtin_popcount(y)<2||__builtin_ctz(y)<__builtin_ctz(x))continue;
    int rest=available^y;
    Cone R;
    for(int mask=rest;;mask=(mask-1)&rest){
     Ray r{};int a=0;
     for(int i=0;i<n;i++){
      if((mask|y)>>i&1)a+=h[i]-(i?h[i-1]:0);
      r.q[i]=a;
     }
     r.mask=1u<<15 |mask | ((rest^mask)<<7);
     R.push_back(r);
     if(!mask)break;
    }
    recurse(R,{});
   }
 }
}
void profile(){
 int g=0;
 for(int j=0;j<n;j++)g=gcd(g,h[j]);
 if(g!=1)return;
 m=0;lcm0=1;
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)for(int b:(i==j?vector<int>{0}:vector<int>{-1,1})){
  int w=h[i]+b*h[j];if(!w)continue;
  f[m++]={i,j,b,w};lcm0=lcm0/gcd(int(lcm0%w),w)*w;
 }
 if(n*n-m==1)return;
 for(int i=0;i<m;i++)f[i].w=lcm0/f[i].w;
 bool init=true;Cone R;Free L;
 for(int i=0;i<n;i++){
  v z={};for(int j=i;j<n&&h[j]==h[i];j++)z[j]=1;
  if(h[i]!=0&&(i==0||h[i]!=h[i-1])){
   if(init)init=false;else L.push_back(z);
  }else R.push_back({z,1U<<i});
 }
 assert(!R.empty() || n==7);
 nodes=leaves=sol=0;maxR=0;
 auto t=chrono::steady_clock::now();if(!R.empty())bounds(R,L);else box();
 double dt=chrono::duration<double>(chrono::steady_clock::now()-t).count();
 cout<<"P "<<n<<" ";for(int k=0;k<n;k++)cout<<h[k]<<",";
 cout<<" "<<nodes<<" "<<leaves<<" "<<sol<<" "<<maxR<<" "<<dt<<endl;
}

int main(int argc,char** argv){
 n=7;
 string t;
 int j=0;
 while(cin>>t){
  if(t!="P"){getline(cin,t);continue;}
  for(int i=0;i<n;i++)cin>>h[i];
  if(argc>=3&& j++%atoi(argv[1])!=atoi(argv[2]))continue;
  profile();
 }
}
