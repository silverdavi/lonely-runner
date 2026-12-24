// Exhaustive check inside [-3,3]^2. C++17. No symmetry quotient except antipodal signs.
// If A has at least one element and at most 14 representatives, count those
// meeting the 5-triple threshold and the necessary slope test.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <numeric>
#include <utility>
#include <vector>
using Point = std::pair<int,int>;
using Mask = uint32_t;
Point plus(Point a, Point b) { return {a.first+b.first, a.second+b.second}; }
Point neg(Point a) { return {-a.first,-a.second}; }
Point rep(Point a) {return a < Point{0,0} ? neg(a) : a;}
int dir(Point a) {
  auto [x,y]=rep(a);
  int g=std::gcd(x,std::abs(y));
  assert(g!=0);
  return (x/g)*13+(y/g+6);
}
int main() {
  std::vector<Point> S;
  for (int x=0;x<=3;++x) for(int y=-3;y<=3;++y)
    if (Point{x,y}>Point{0,0}) S.emplace_back(x,y);
  assert(S.size()==24);
  auto bit=[&](Point p) {
    auto it=std::find(S.begin(),S.end(),rep(p));
    assert(it!=S.end());
    return Mask(1)<<(it-S.begin());
  };
  std::array<std::vector<Mask>,24> through;
  for (int i=0;i<24;++i) {
    for(auto a:S) for(auto y:{a,neg(a)}) {
      auto z=neg(plus(y,S[i]));
      if (y>z || z==Point{0,0} || std::abs(z.first)>3 || std::abs(z.second)>3) continue;
      through[i].push_back(bit(y)|bit(z));
    }
  }
  // Each representative in the direction contributes a zero. Each pair
  // contributes one coincidence up to sign for each sum or difference direction.
  auto slopes=[&](Mask A) {
    std::array<int,91> n{};
    for (int i=0;i<24;++i) if ((A>>i)&1) {
      n[dir(S[i])]+=2;
      for(int j=0;j<i;++j) if ((A>>j)&1) {
        n[dir(plus(S[i],S[j]))]++;
        n[dir(plus(S[i],neg(S[j])))]++;
      }
    }
    return std::find(n.begin(),n.end(),1)==n.end();
  };
  std::array<int,15> all{},five{},both{};
  Mask witness=0;
  for (auto [x,y]:S)
    if (x*x+x*y+y*y<9 && Point{x,y}!=Point{1,-1}) witness|=bit({x,y});
  bool seen=false;
  for(Mask A=1; A<(1u<<24); ++A) {
    int r=__builtin_popcount(A);
    if(r>14) continue;
    all[r]++;
    bool pass=true;
    for(Mask W=A;W;W&=W-1) {
      int i=__builtin_ctz(W),count=0;
      for(Mask req:through[i]) count+=((A&req)==req);
      if(count<5) {pass=false;break;}
    }
    if(!pass)continue;
    five[r]++;
    if(slopes(A)) {
      both[r]++;
      if (A==witness) seen=true;
    }
  }
  assert(seen);
  std::cout<<"representatives candidates five_triples also_slope_test\n";
  for(int r=1;r<=14;r++)std::cout<<r<<" "<<all[r]<<" "<<five[r]<<" "<<both[r]<<"\n";
}
