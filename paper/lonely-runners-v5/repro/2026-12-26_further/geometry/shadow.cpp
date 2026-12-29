#include <cstdio>
#include <algorithm>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <vector>
#include <numeric>
#include <set>
#include <array>
using namespace std;
constexpr int M=125,B=245;
struct Cut{int a,b;}; // primitive shadow direction
struct Profile{
 int ys[8],count,weight;
 int v[8],t[8],w[8];
 int L;
};
int h[8],limit,limdist,limrep;
uint8_t tab[375][375];
int aa[126][130],bb[126][130];
int seen[126][130];
int cnt;
long long all,ntry,cov,fail,nt;
int hist[250];
array<int,7> dst;
set<array<int,7>> goals;
vector<int> opts[125];
struct Pt{int h,t,m;};
int test(int H,int U){
 // t_i = floor((2U*h_i + H)/(2H))
 ++nt;
 Pt z[8]={{0,1,1}};
 int n=1,distinct=0;
 for(int i=0;i<7;i++)if(h[i]){
   if(n>1&&z[n-1].h==h[i]){z[n-1].m++;continue;}
   z[n++]={h[i],tab[H][U*h[i]%H]+U*h[i]/H,1};
 }
 if(!z[n-1].t)return 1000;
 int best=1000;
 ++cnt;
 int xx[64],yy[64],num=0;
 for(int i=1;i<n;i++)for(int j=0;j<=i;j++){
  for(int s=(j==i?0:-1);s<=1;s+=2){
   int x=z[i].h+s*z[j].h,y=z[i].t+s*z[j].t;
   int a=aa[x][y+1],b=bb[x][y+1];int &v=seen[a][b+1];
   if(v==cnt||v==-cnt){v=-cnt;continue;}
   v=cnt;xx[num]=a;yy[num++]=b;
  }
 }
 for(int i=0;i<num;i++){
   int a=xx[i],b=yy[i];
   if(seen[a][b+1]!=cnt)continue;
   int q=a,omit=-1;
   int x[8]={a};
   for(int j=1;j<n;j++){
    int u=abs(a*z[j].t-b*z[j].h);
    x[j]=u;q+=u*z[j].m;
    if(!u)omit=j;
    else for(int l=0;l<j;l++)if(x[l]==u)omit=j;
   }
   assert(omit>0);q-=x[omit];
   if(q<best){
    best=q;
    if(q<=31)return q;
    int k=0;
    for(int j=0;j<n;j++)for(int m=(j==omit);m<z[j].m;m++)dst[k++]=x[j];
    while(k<7)dst[k++]=0;
   }
 }
 return best;
}
int attempt(int cap){
 int last=0;
 int ans=1000;
 for(int i=6;i>=0;i--){
  int a=h[i];if(!a||a==last)continue;
  last=a;
  // All left and right endpoints for this height, reduced by reflection.
  int d=3*a;
  for(int r=1;r*2<=d;r++){
   if(r%3==0)continue;
   bool good=true;
   for(int j=0;j<7;j++){int m=(r*h[j])%d;if(m>a&&m<2*a){good=false;break;}}
   if(!good)continue;
   array<int,7> old=dst;
   int q=test(d,r);
   if(q<ans)ans=q;else dst=old;
   if(ans<=31)return ans;
  }
 }
 return ans;
}
void run(){
 ++all;
 int m=0,g=0,S=0;
 for(int i=0;i<7;i++){
   S+=h[i];g=gcd(g,h[i]);m+=!h[i];
   for(int j=0;j<i;j++)m+=(1+!h[i])*(h[j]==h[i]);
 }
 if(g!=1||m==1||S<=31)return;
 ++ntry;
 int cap=m?limrep:limdist;
 int r=attempt(cap);
 if(r<=cap){
   ++cov;hist[r]++;
   if(r>31){sort(dst.begin(),dst.end());goals.insert(dst);}
 }else{
   if(fail++<50000000){printf("F %d",r);for(int i=0;i<7;i++)printf(" %d",h[i]);puts("");}
 }
}
void rec(int i,int rem){
 if(i==7){run();return;}
 for(int j=i?h[i-1]:0;j*(7-i)<=rem;j++){
  h[i]=j;rec(i+1,rem-j);
  if(i==0){fprintf(stderr,"%d %d all=%lld tested=%lld failed=%lld sets=%zu\n",h[0],h[1],all,ntry,fail,goals.size());}
 }
}
int main(int argc,char**v){
 limit=atoi(v[1]);limdist=atoi(v[2]);limrep=atoi(v[3]);
 assert(limit<=124);
 for(int i=1;i<=372;i++)for(int j=0;j<i;j++)tab[i][j]=(2*j>=i);
 for(int i=1;i<126;i++)for(int j=-1;j<=128;j++){int g=gcd(i,j);aa[i][j+1]=i/g;bb[i][j+1]=j/g;}
 rec(0,limit);
 printf("done all=%lld tested=%lld nt=%lld covered=%lld failed=%lld sets=%zu\n",all,ntry,nt,cov,fail,goals.size());
 for(int i=0;i<=max(limdist,limrep);i++)if(hist[i])printf("H %d %d\n",i,hist[i]);
 for(auto p:goals){
   printf("P");for(int v:p)printf(" %d",v);puts("");
 }
}
