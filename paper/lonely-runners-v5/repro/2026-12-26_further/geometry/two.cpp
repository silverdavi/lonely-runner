// Determinant-independent exact rational directions test using exterior coordinates.
// Build with -ftrapv. All integer reductions use primitive rays.
#include <cstdint>
#include <cassert>
#include <string>
#include <vector>
#include <iostream>
#include <algorithm>
#include <array>
#include <numeric>


using namespace std;
using I=int64_t;
using U=uint64_t;
using J=__int128;
constexpr int K=8,D=28,M=64,T=M*M;
using V=array<I,D>;
struct Ray{V v;U m;};
using Cone=vector<Ray>;
struct F{int i,j,s;};
struct Func{int a,b,c,d;};
struct Quad{int a,b,c,d,e,f;};
int n,d,m,ix[K][K],ids[M][M],num;
struct Triple{int i,j,k;bool a,b;};
vector<Triple> implications;int singles[K];U forbidden[M]={};

F ev[M];
Func form[T];
vector<Quad> pl;
struct Stats{
 long long total=0,sol=0,irr=0,sign=0,hit=0,flat=0,forced=0;
 int maxr=0;
} stat;
I get(const V&r,int j){return j>0?r[j-1]:(j<0?-r[-j-1]:0);}
I val(const V&r,const Func&f){return get(r,f.a)+get(r,f.b)+get(r,f.c)+get(r,f.d);}
J quad(const V&r,const V&s,const Quad&q){
 auto f=[&](int i,int j){return J(r[i])*s[j]+J(r[j])*s[i];};
 return f(q.a,q.b)-f(q.c,q.d)+f(q.e,q.f);
}
J gcd128(J a,J b){if(a<0)a=-a;if(b<0)b=-b;while(b){J z=a%b;a=b;b=z;}return a;}
V mix(const V& x,const V& y,J u,J v){
 J tmp[D],g=0;V r{};
 for(int j=0;j<d;j++){tmp[j]=u*x[j]+v*y[j];if(g!=1)g=gcd128(g,tmp[j]);}
 assert(g>0);
 for(int j=0;j<d;j++){J z=tmp[j]/g;assert(z>=0&&z<(J(1)<<37));r[j]=I(z);}
 return r;
}
int omit=-1; void dfs(const Cone&);
template<class H>void cut(const Cone&R,H h){
 int l=R.size();vector<int> p,q;Cone C;
 for(int i=0;i<l;i++){
  J x=h(i);
  if(x>0)p.push_back(i);else if(x<0)q.push_back(i);else C.push_back(R[i]);
 }
 if(p.empty()||q.empty())return;
 for(int i:p)for(int j:q){
  U mask=R[i].m|R[j].m;bool ok=true;
  for(int k=0;k<l;k++)if(k!=i&&k!=j&&!(R[k].m&~mask)){ok=false;break;}
  if(ok)C.push_back({mix(R[i].v,R[j].v,-h(j),h(i)),mask});
 }
 assert(!C.empty());dfs(C);
}
void cutform(const Cone&R,int k){
 cut(R,[&](int i){return val(R[i].v,form[k]);});
}
bool reducible(const Cone&R){
 int L=R.size();
 for(const Quad&q:pl){
  bool pos=false,neg=false,init=true;
  int e=-1,f=-1;
  for(int i=0;i<L;i++){
   for(int j=i;j<L;j++){
    J c=quad(R[i].v,R[j].v,q);
    if(!c)continue;
    if(c>0)pos=true;else neg=true;
    if(init){e=i;f=j;init=false;}
    else{
     if(e!=i&&e!=j)e=-1;
     if(f!=i&&f!=j)f=-1;
    }
    if(pos&&neg&&e==-1&&f==-1)break;
   }
   if(pos&&neg&&e==-1&&f==-1)break;
  }
  if(pos!=neg){stat.sign++;return true;}
  if(!pos)continue;
  if(L==2){
   // x*r0 + y*r1, x,y > 0. A x² + B xy + C y² = 0.
   J A=quad(R[0].v,R[0].v,q)/2,B=quad(R[0].v,R[1].v,q),C=quad(R[1].v,R[1].v,q)/2;
   if(A==0){
    if(B&&C&&((B>0)!=(C>0)))dfs({{mix(R[0].v,R[1].v,C<0?-C:C,B<0?-B:B),R[0].m|R[1].m}});
    return true;
   }
   J disc=B*B-4*A*C;
   if(disc<0){stat.irr++;return true;}
   J z=0;
   for(J t=J(1)<<63;t;t>>=1)if((z+t)<=disc/(z+t))z+=t;
   if(z*z!=disc){stat.irr++;return true;}
   for(J a:{-B+z,-B-z}){
    if(a&&((a>0)==(A>0)))dfs({{mix(R[0].v,R[1].v,a<0?-a:a,2*(A<0?-A:A)),R[0].m|R[1].m}});
    if(!z)break;
   }
   return true;
  }
  if(e!=-1||f!=-1){
   int j=max(e,f);
   stat.flat++;
   cut(R,[&](int i){return quad(R[j].v,R[i].v,q)/(i==j?2:1);});return true;
  }
 }
 return false;
}
void dfs(const Cone&R){
 stat.total++;if(stat.total%1000000==0)cerr<<stat.total<<" "<<stat.sol<<endl;stat.maxr=max(stat.maxr,int(R.size()));
 if(reducible(R))return;
 // For each event pair, signs of their oriented area over the current cone.
 int8_t sign[M][M];U equal[M]={},alt[M]={};
 for(int k=0;k<num;k++){
  auto &f=form[k];int s=0;
  for(auto &r:R){
   I w=val(r.v,f);if(w>0)s|=1;else if(w<0)s|=2;
   if(s==3)break;
  }
  // table order indexed directly by pair below
  sign[k/M][k%M]=s;
 }
 int id=0;U pos[M]={},neg[M]={};
 U unpaired=0;
 for(int i=0;i<m;i++){
  for(int j=i+1;j<m;j++){
   int s=sign[id/M][id%M];id++;
   if(s==0){equal[i]|=U(1)<<j;equal[j]|=U(1)<<i;}
   if(s==3){alt[i]|=U(1)<<j;alt[j]|=U(1)<<i;}
   if(s==1){pos[i]|=U(1)<<j;neg[j]|=U(1)<<i;}
   if(s==2){neg[i]|=U(1)<<j;pos[j]|=U(1)<<i;}
  }
  if(equal[i]&forbidden[i])return; if(i==omit){ if(equal[i])return;alt[i]=0;continue;}
  alt[i]&=~forbidden[i];if(omit>=0)alt[i]&=~(U(1)<<omit);
  if(!equal[i]){
   if(!alt[i]&&omit>=0)return;
   unpaired|=U(1)<<i;
  }
 }
#ifndef BASIC_ONLY
 if(R.size()>=4){
 // Projective ordering in each known half-circle, propagation of signs
 // through proportionalities and positive combinations of event roots.
 bool changed=true;
 for(int iter=0;iter<8&&changed;iter++){
  changed=false;
  for(int i=0;i<m;i++)for(U z=equal[i]&~((U(1)<<i)-1);z;z&=z-1){
   int j=__builtin_ctzll(z);
   bool same=((pos[i]&pos[j])||(neg[i]&neg[j])),flip=((pos[i]&neg[j])||(neg[i]&pos[j]));
   if(same&&flip)return;
   if(!same&&!flip)continue;
   U &a=same?pos[j]:neg[j],&b=same?neg[j]:pos[j];
   if(a!=pos[i]||b!=neg[i]){
    changed=true;a|=pos[i];pos[i]=a;b|=neg[i];neg[i]=b;
   }
  }
  // All selected directions are distinct modulo sign from i. Orient
  // each so its angle belongs to (i, i+pi) and apply transitivity.
  for(int h0=0;h0<n;h0++){
   int h=singles[h0];U P=pos[h],N=neg[h];
   U adj[M]={};
   for(U t=P|N;t;t&=t-1){
    int i=__builtin_ctzll(t);
    adj[i]=((P>>i)&1)?((pos[i]&P)|(neg[i]&N)):((neg[i]&P)|(pos[i]&N));
   }
   for(U t=P|N;t;t&=t-1){
    int i=__builtin_ctzll(t);
    U from=((P>>i)&1)?((neg[i]&P)|(pos[i]&N)):((pos[i]&P)|(neg[i]&N));
    for(U z=from;z;z&=z-1)adj[__builtin_ctzll(z)]|=adj[i];
   }
   for(U t=P|N;t;t&=t-1){
    int i=__builtin_ctzll(t);U a=adj[i]&P,b=adj[i]&N;
    if((N>>i)&1)swap(a,b);
    if((a&~pos[i])||(b&~neg[i])){changed=true;pos[i]|=a;neg[i]|=b;}
   }
  }
  for(auto t:implications){
   U a=(t.a?neg[t.i]:pos[t.i])&(t.b?neg[t.j]:pos[t.j]);
   U b=(t.a?pos[t.i]:neg[t.i])&(t.b?pos[t.j]:neg[t.j]);
   if((a&~pos[t.k])||(b&~neg[t.k])){pos[t.k]|=a;neg[t.k]|=b;changed=true;}
  }
  for(int i=0;i<m;i++){
   if((pos[i]&neg[i])||((pos[i]|neg[i])&(equal[i]|(U(1)<<i))))return;
   if(!changed)continue;
   for(U t=pos[i];t;t&=t-1)neg[__builtin_ctzll(t)]|=U(1)<<i;
   for(U t=neg[i];t;t&=t-1)pos[__builtin_ctzll(t)]|=U(1)<<i;
   alt[i]&=~(pos[i]|neg[i]);if(!alt[i]&&!equal[i]&&omit>=0&&i!=omit)return;
  }
 }
 for(int i=0;i<m;i++){
  if((pos[i]&neg[i])||((pos[i]|neg[i])&(equal[i]|(U(1)<<i))))return;
  alt[i]&=~(pos[i]|neg[i]);
 }
 }
#endif
 // Equal directions have the same sign pattern up to an overall reversal.
 for(int i=0;i<m;i++){
  U z=(equal[i]|alt[i])&~((U(1)<<i)-1);
  while(z){
   int j=__builtin_ctzll(z);z&=z-1;
   bool bad=(equal[i]&(pos[j]|neg[j]))||(equal[j]&(pos[i]|neg[i]))||
       (((pos[i]&pos[j])||(neg[i]&neg[j]))&&((pos[i]&neg[j])||(neg[i]&pos[j])));
   if(equal[i]&(U(1)<<j)){
    if(bad)return;
    U diff=(equal[i]|(U(1)<<i))^(equal[j]|(U(1)<<j));
    if(diff){
     int k=__builtin_ctzll(diff);stat.forced++;
     return cutform(R,ids[((equal[i]>>k)&1)?j:i][k]);
    }
   }else if(bad){
    alt[i]&=~(U(1)<<j);alt[j]&=~(U(1)<<i);
   }
  }
  if(!alt[i]&&!equal[i]&&omit>=0&&i!=omit)return;
 }
 if(!unpaired){
  stat.sol++;{
   cout<<"S "<<n<<" "<<R.size();
   for(auto &r:R){cout<<" R";for(int k=0;k<d;k++)cout<<" "<<r.v[k];}
   cout<<endl;
  }
  return;
 }
 int best=1000,x=-1;
 for(U u=unpaired;u;u&=u-1){
  int i=__builtin_ctzll(u);
  int size=__builtin_popcountll(alt[i]);
  if(size<best){best=size;x=i;if(size==0)break;}
 }
 if(omit<0){omit=x;dfs(R);omit=-1;}
 for(U u=alt[x];u;u&=u-1){
  int y=__builtin_ctzll(u);
  cutform(R,ids[x][y]);
 }
}
void run(vector<int> b){
 stat=Stats{};
 int a[K],nn=0;
 for(int j=0;j<int(b.size());j++)for(int i=0;i<b[j];i++)a[nn++]=j;
 assert(nn==n);
 d=m=0;pl.clear();
 for(int i=0;i<n;i++)for(int j=i;j<n;j++){
  if(a[i]!=a[j]){ix[i][j]=++d;ix[j][i]=-d;}
  else ix[i][j]=ix[j][i]=0;
  if(i==j)ev[m++]={i,j,0};else{ev[m++]={i,j,1};ev[m++]={i,j,-1};}
 }
 // The last slot is a permanent zero, used for pairs on one line.
 auto k=[&](int i,int j){return ix[i][j]?ix[i][j]-1:D-1;};
 assert(d<D);
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)for(int l=j+1;l<n;l++)for(int t=l+1;t<n;t++)
  pl.push_back({k(i,j),k(l,t),k(i,l),k(j,t),k(i,t),k(j,l)});
 num=0;
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++){
  auto x=ev[i],y=ev[j];
  ids[i][j]=ids[j][i]=num;
  form[num++]={ix[x.i][y.i],y.s*ix[x.i][y.j],x.s*ix[x.j][y.i],x.s*y.s*ix[x.j][y.j]};
 }
 Cone R;
 for(int i=0;i<n;i++)for(int j=i+1;j<n;j++)if(a[i]!=a[j]){
  V r{};
  for(int x=i;x<n&&a[x]==a[i];x++)for(int y=j;y<n&&a[y]==a[j];y++)r[k(x,y)]=1;
  R.push_back({r,U(1)<<k(i,j)});
 }
 implications.clear();
 for(int i=0;i<m;i++)if(!ev[i].s)singles[ev[i].i]=i;
 auto coord=[](int i,int t){return int(ev[i].i==t)+ev[i].s*int(ev[i].j==t);};
 for(int i=0;i<m;i++)for(int j=i+1;j<m;j++)for(int r:{1,-1})
 for(int k=0;k<m;k++)for(int a:{-2,-1,1,2}){
  bool match=true;
  for(int z=0;z<n;z++)if(coord(i,z)+r*coord(j,z)!=a*coord(k,z)){match=false;break;}
  if(!match)continue;
  implications.push_back({i,j,k,a<0,r*a<0});
  implications.push_back({i,k,j,r>0,r*a<0});
  implications.push_back({j,k,i,r>0,a<0});
 }

 fill(forbidden,forbidden+M,0);
 #ifdef ALL_BRANCHES
 if(true)dfs(R);
#else
 if((int)b.size()!=n)dfs(R);
#endif
 else{
  auto tri=[](int anchor,int j,int k){
   int a=(anchor+j)%n,c=(anchor+k)%n;
   int s=((a<anchor)==(c<anchor))?-1:1;
   if(a>c)swap(a,c);
   for(int z=0;z<m;z++)if(ev[z].i==a&&ev[z].j==c&&ev[z].s==s)return z;
   abort();
  };
  for(int j=1;j<n;j++)for(int k=j+1;k<n;k++)if(pair(j,k)<=pair(n-k,n-j)){
   cutform(R,ids[singles[0]][tri(0,j,k)]);
   for(int a=0;a<n;a++)for(int f:{tri(a,j,k),tri(a,n-k,n-j)}){
    forbidden[singles[a]]|=U(1)<<f;forbidden[f]|=U(1)<<singles[a];
   }

  }
 }

 cout<<"P ";for(int i:b)cout<<i;
 cout<<" "<<stat.total<<" "<<stat.sol<<" "<<stat.irr<<" "<<stat.sign<<" "<<stat.flat<<" "<<stat.forced<<" "<<stat.maxr<<endl;
}
void generate(vector<int> b,int rem){
 if(rem==0){
  if(b.size()==1)return;
  auto x=b;
  for(int j=0;j<2;j++){
   for(int i=0;i<int(x.size());i++){if(x>b)return;rotate(x.begin(),x.begin()+1,x.end());}
   reverse(x.begin(),x.end());
  }
  run(b);return;
 }
 for(int i=1;i<=rem;i++){b.push_back(i);generate(b,rem-i);b.pop_back();}
}
int main(int argc,char**argv){
 for(int k=1;k<argc;k++){
  string arg=argv[k];
  if(arg.size()>1){
   vector<int> b;n=0;for(char s:arg){b.push_back(s-'0');n+=b.back();}
   assert(n<=7);run(b);
  }else{n=atoi(argv[k]);assert(n<=7);generate({},n);}
 }
}
