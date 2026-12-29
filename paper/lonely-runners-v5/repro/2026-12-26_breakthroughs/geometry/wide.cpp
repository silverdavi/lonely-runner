// Gale pair-compatibility proof search. Coordinates are determinant coordinates.
#include <cstdint>
#include <cstdlib>
#include <cassert>
#include <algorithm>
#include <map>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
using W=__uint128_t;
struct U{
 W a,b;
 U(W x=0,W y=0):a(x),b(y){}
 U operator|(U q)const{return U(a|q.a,b|q.b);}
 U operator&(U q)const{return U(a&q.a,b&q.b);}
 U operator~()const{return U(~a,~b);}
 U operator-(int x)const{assert(x==1);return U(a-1,b-W(!a));}
 U operator<<(int s)const{return s>=128?U(0,a<<(s-128)):U(a<<s,0);}
 U operator>>(int s)const{return s>=128?U(b>>(s-128)):U(a>>s);}
 U&operator|=(U q){return *this=*this|q;}
 U&operator&=(U q){return *this=*this&q;}
 bool operator==(U q)const{return a==q.a&&b==q.b;}
 explicit operator bool()const{return a||b;}
 explicit operator uint64_t()const{return uint64_t(a);}
};

using P=pair<int,int>;
constexpr int K=256;
U bit(int i){return U(1)<<i;}
int first(U u){
 if(uint64_t(u))return __builtin_ctzll(uint64_t(u));
 if(uint64_t(u>>64))return 64+__builtin_ctzll(uint64_t(u>>64));
 if(uint64_t(u>>128))return 128+__builtin_ctzll(uint64_t(u>>128));
 return 192+__builtin_ctzll(uint64_t(u>>192));
}
int card(U u){return __builtin_popcountll(uint64_t(u))+__builtin_popcountll(uint64_t(u>>64))+__builtin_popcountll(uint64_t(u>>128))+__builtin_popcountll(uint64_t(u>>192));}
struct Edge{int i,j;U mask;};
struct State{U N,g[K];};
int D,N;
long long nodes;
vector<P>p;
vector<vector<Edge>> E;
int dir[K][K][2];
bool bad=false;
void visit(U chosen,State& s){
 nodes++;
 int n=card(chosen);assert(n<=11);
 U pool=s.N;
 for(U t=chosen;t;t&=t-1)pool &=s.g[first(t)];
 if(chosen&~pool)return;
 if(n==11)pool=chosen;
 State g{};for(U t=pool;t;t&=t-1){int i=first(t);g.g[i]=s.g[i]&pool;}
 bool change=true;
 while(change){
  change=false;
  for(U t=pool;t;t&=t-1){
   int i=first(t);if(!(pool&bit(i)))continue;
   for(U u=t&g.g[i]&pool;u;u&=u-1){
    int j=first(u);U m=bit(i)|bit(j),support=m|chosen;
    bool ok=true;
    auto common=pool&g.g[i]&g.g[j];
    if(card(support)>11)ok=false;
    for(int q=0;ok&&q<1+(i!=j);q++){
      ok=false;
      for(const auto& e:E[dir[i][j][q]]){
       if(e.mask==m||e.mask&~common||!(g.g[e.i]&bit(e.j)))continue;
       if(card(support|e.mask)>11)continue;
       ok=true;break;
      }
    }
    if(ok)continue;
    change=true;
    if(i==j||(bit(j)&chosen))pool&=~bit(i);
    if(bit(i)&chosen)pool&=~bit(j);
    if(chosen&~pool)return;
    g.g[i]&=~bit(j);g.g[j]&=~bit(i);
    if(!(pool&bit(i)))break;
   }
  }
 }
 g.N=pool;
 int best=1000000;vector<U> branch;
 for(U t=chosen;t;t&=t-1){
  int i=first(t);
  for(U u=t;u;u&=u-1){
   int j=first(u);
   U m=bit(i)|bit(j);
   for(int q=0;q<1+(i!=j);q++){
    vector<U> rhs;bool hit=false;
    for(const auto&e:E[dir[i][j][q]]){
     if(e.mask==m||e.mask&~pool||!(g.g[e.i]&bit(e.j)))continue;
     if(!(e.mask&~chosen)){hit=true;break;}
     if(card(chosen|e.mask)<=11)rhs.push_back(e.mask);
     if(int(rhs.size())>=best)break;
    }
    if(hit||int(rhs.size())>=best)continue;
    if(rhs.empty())return;
    best=int(rhs.size());branch=std::move(rhs);
   }
  }
 }
 if(branch.empty()){
   cerr<<"SURVIVOR "<<D<<" n="<<n;
   for(U t=chosen;t;t&=t-1){auto [x,y]=p[first(t)];cerr<<" "<<x<<","<<y;}
   cerr<<endl;exit(2);
 }
 for(U r:branch)visit(chosen|r,g);
}
void run(int a,int b){
 int c=D/a;
 p={{D,0},{0,D}};
 for(int x=0;x<=D;x++)for(int y=-D;y<=D;y++){
  if((x==0&&y<=0)||(x==D&&y==0)||(x==0&&y==D))continue;
  if(y%c||(x-b*(y/c))%a)continue;
  p.emplace_back(x,y);
 }
 N=p.size();assert(N<K);
 for(int flip:{1,-1})for(int sw:{0,1}){
  if(flip==1&&sw==0)continue;
  vector<P> tmp;
  for(int t=2;t<N;t++){
    auto [x,y]=p[t];y*=flip;if(sw)swap(x,y);
    if(x<0||(!x&&y<0)){x=-x;y=-y;}
    tmp.push_back({x,y});
  }
  sort(tmp.begin(),tmp.end());
  if(lexicographical_compare(tmp.begin(),tmp.end(),p.begin()+2,p.end()))return;
 }
 State g{};g.N=bit(N)-1;
 map<P,int> mp;E.clear();
 for(int i=0;i<N;i++)for(int j=i;j<N;j++){
  auto [x,y]=p[i];auto [u,v]=p[j];
  if(abs(x*v-y*u)>D*D)continue;
  g.g[i]|=bit(j);g.g[j]|=bit(i);
  for(int q=0;q<1+(i!=j);q++){
   int sign=i==j?0:(q==0?1:-1);
   int X=x+sign*u,Y=y+sign*v,G=gcd(X,Y);assert(G);
   if(X<0||(!X&&Y<0))G=-G;
   P point{X/G,Y/G};
   auto [it,ins]=mp.emplace(point,int(mp.size()));if(ins)E.emplace_back();
   int k=it->second;
   dir[i][j][q]=k;
   E[k].push_back({i,j,bit(i)|bit(j)});
  }
 }
 visit(3,g);
}
int main(int argc,char**argv){
 assert(argc==3);int lo=atoi(argv[1]),hi=atoi(argv[2]);assert(lo>0&&lo<=hi&&hi<=84);
 for(D=lo;D<=hi;D++){
   nodes=0;int grids=0;
   for(int a=1;a<=D;a++)if(D%a==0)for(int b=0;b<a;b++){run(a,b);grids++;}
   cout<<"D "<<D<<" grids "<<grids<<" nodes "<<nodes<<endl;
 }
}
