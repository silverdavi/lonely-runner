// Affine branching for clean Gale lists of rank k in {3,4} and length k+4.
// Compile with overflow trapping (-ftrapv), assertions ENABLED.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <limits>
#include <numeric>
#include <vector>
#ifdef NDEBUG
#error This checker requires assertions.
#endif
using namespace std;
using I = int64_t;
constexpr int K=4,N=8,T=17;
int k,n,t;   // t = k*4 initial free parameters
using F = array<I,T>;
using Vec = array<F,K>;
using Dir = array<I,K>;
struct Event { int i,j,b; };  // p_i + b p_j, unary for b=0
vector<Event> events;

I magnitude(I x) {
    assert(x != numeric_limits<I>::min());
    return abs(x);
}
struct State {
    // p[i][d] is the numerator of coordinate d of row i, first the
    // constant term, then t parameter coefficients; common denominator
    // p[0][0][0] kept positive. Pivot columns become identically zero.
    Vec p[N]={};
    int free;

    bool possible() const {
        I q=p[0][0][0];
        assert(q>0);
        for (int i=k;i<n;i++) {
            bool nonzero=false;
            for (int d=0;d<k;d++) {
                I c=p[i][d][0],a=q;
                for(int l=1;l<=t;l++) a+=magnitude(p[i][d][l]);
                // Every parameter is in [-1,1], and so is this coordinate.
                if(magnitude(c)>a) return false;
                if(c || a>q) nonzero=true;
            }
            if(!nonzero) return false;
            for(int j=0;j<i;j++) {
                bool same=true,opp=true;
                for(int d=0;d<k && (same || opp);d++) {
                    for(int l=0;l<=t;l++) {
                        if(p[i][d][l]!=p[j][d][l]) same=false;
                        if(p[i][d][l]!=-p[j][d][l]) opp=false;
                    }
                }
                if(same || opp) return false;
            }
        }
        return true;
    }
    bool impose(const F& h) {
        // Eliminate a parameter using h=0, then cancel a common gcd.
        int w=t;
        while(w>0 && !h[w]) w--;
        if(!w) return !h[0];
        I g=0;
        for(int i=0;i<n;i++) for(int d=0;d<k;d++) {
            F &f=p[i][d];
            I b=f[w]*(h[w]<0?-1:1),a=magnitude(h[w]);
            for(int l=0;l<=t;l++) {
                f[l]=a*f[l]-b*h[l];
                if(g!=1) g=gcd(g,magnitude(f[l]));
            }
        }
        assert(g);
        if(g!=1) for(int i=0;i<n;i++) for(int d=0;d<k;d++)
            for(int l=0;l<=t;l++) p[i][d][l]/=g;
        --free;
        return true;
    }
    I coord(Event e,int d,int l) const {
        return p[e.i][d][l]+e.b*p[e.j][d][l];
    }
    bool aim(Event e,const Dir& v) {
        // Restrict event e to span(v).
        int w=0;
        while(w<k && !v[w]) w++;
        assert(w<k);
        for(int d=0;d<k;d++) if(d!=w) {
            F h{};
            for(int l=0;l<=t;l++)
                h[l]=v[w]*coord(e,d,l)-v[d]*coord(e,w,l);
            if(!impose(h)) return false;
        }
        return possible();
    }
    Dir fixed(Event e) const {
        // Unique primitive representative if all coefficient vectors lie in
        // one line, zero array for a varying direction.
        Dir v{};
        bool found=false;
        int w=0;
        for(int l=0;l<=t;l++) {
            if(!found) {
                I g=0;
                for(int d=0;d<k;d++) {
                    v[d]=coord(e,d,l);
                    g=gcd(g,magnitude(v[d]));
                }
                if(!g) continue;
                while(!v[w]) w++;
                if(v[w]<0) g=-g;
                for(int d=0;d<k;d++) v[d]/=g;
                found=true;
            } else for(int d=0;d<k;d++) {
                if(v[d]*coord(e,w,l)!=v[w]*coord(e,d,l)) return Dir{};
            }
        }
        assert(found);
        return v;
    }
};
long long nodes=0,leaves=0;
void dump(const State& s) {
    cout<<"S "<<k<<" "<<s.free;
    for(int i=0;i<n;i++) {
        cout<<" R";
        for(int d=0;d<k;d++) for(int l=0;l<=t;l++) cout<<" "<<s.p[i][d][l];
    }
    cout<<'\n';
}
void go(const State& s,int used,int omit=-1) {
    nodes++; if(nodes%500000==0) cerr<<nodes<<" "<<leaves<<endl;
    Dir dirs[N*N]={};
    int count=int(events.size());
    for(int j=0;j<count;j++) dirs[j]=s.fixed(events[j]);
    for(int j=0;j<count;j++) {
        if(dirs[j]==Dir{} || j==omit) continue;
        bool found=false;
        for(int i=0;i<count;i++)
            if(i!=j && dirs[j]==dirs[i]) {found=true;break;}
        if(found) continue;
        auto z=events[j];
        if(omit<0 && (z.i>=k || (z.i==k-1 && (z.b==0 || (z.j==k-2 && z.b==-1)))))
            go(s,used,j);
        // This fixed event must have a nonfixed partner. Rows after the
        // used prefix are still independent and signed-permutation symmetric.
        for(int i=0;i<count;i++) if(dirs[i]==Dir{}) {
            auto e=events[i];
            if(e.i>=used) {
                if(e.b==-1) continue;
                bool two_new=(e.i==used+1 && e.j==used && e.b==1);
                if(!two_new && e.i!=used) continue;
            }
            State a=s;
            if(a.aim(e,dirs[j])) {
                assert(0<=a.free && a.free<s.free);
                go(a,max(used,e.i+1),omit);
            }
        }
        return;
    }
    leaves++;
    dump(s);
}
int main(int argc,char** argv) {
    assert(argc==2);
    k=atoi(argv[1]); assert(k==3 || k==4);
    n=k+4; t=k*4;
    State init; init.free=t;
    for(int i=0;i<n;i++) {
        if(i<k) init.p[i][i][0]=1;
        else for(int d=0;d<k;d++) init.p[i][d][1+(i-k)*k+d]=1;
        for(int j=0;j<i;j++) {
            events.push_back({i,j,1});
            events.push_back({i,j,-1});
        }
        events.push_back({i,i,0});
    }
    assert(int(events.size())==n*n);
    go(init,k);
    cout.flush();
    assert(cout.good());
    cerr<<"k="<<k<<" n="<<n<<" states="<<nodes<<" leaves="<<leaves<<"\n";
}
