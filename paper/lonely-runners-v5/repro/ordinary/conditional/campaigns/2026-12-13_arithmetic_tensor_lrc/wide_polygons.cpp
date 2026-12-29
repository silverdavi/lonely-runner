// Exact polygon verification for wide angular price tables, with GMP.
// The input is produced by wide_exact.py. Build with assertions enabled.
#ifdef NDEBUG
#error Assertions required
#endif
#include <gmpxx.h>
#include <algorithm>
#include <vector>
#include <memory>
#include <iostream>
#include <cstdlib>
#include <cassert>
#include <cstdint>
#include <climits>
using namespace std;
using z=mpz_class;
using q=mpq_class;
using i64=long;
using i128=__int128;
static_assert(sizeof(long)==8,"64-bit long required");
static z big(i128 a){
    bool neg=a<0;
    __uint128_t m=neg? -__uint128_t(a):__uint128_t(a);
    z h; mpz_import(h.get_mpz_t(),1,1,sizeof(m),0,0,&m);
    if(neg)h=-h;
    return h;
}
struct Term { i64 a,b,c,h; };
struct Line { z a,b,c; }; // a*x+b*y=c
struct Aff {
    i128 a=0,b=0,c=0;
    void plus(const Term &t,i64 r){
        // h * [r * (a x+b y+c) - U*r*(r+1)/2]
        i128 f=i128(t.h)*r;
        a+=f*t.a; b+=f*t.b; c+=f*(t.c-(U/2)*(r+1));
    }
    static i64 U;
};
i64 Aff::U;
struct Vertex{
    z X,Y,D;
    i64 x,y;
    q low,high;
    Vertex(z a,z b,z d,const z &scale,i64 U):X(a),Y(b),D(d){
        if(D<0){X=-X; Y=-Y; D=-D;}
        assert(D>0 && X>0 && Y>=0 && X>=Y);
        z g=gcd(gcd(X,Y),D);
        X/=g; Y/=g; D/=g;
        z div=U*D;
        z u=(X*scale)/div, v=(Y*scale)/div;
        assert(u.fits_slong_p() && v.fits_slong_p());
        x=u.get_si(); y=v.get_si();
        z unit=1000000000L;
        z p=unit;
        for(int j=0;j<3;++j)p=p*p;
        p=p*D/X;
        for(int j=0;j<3;++j)mpz_sqrt(p.get_mpz_t(),p.get_mpz_t());
        low=q(p,unit);low.canonicalize();
        high=q(p+1,unit);high.canonicalize();
    }
    z dot(const Line& l)const{return l.a*X+l.b*Y-l.c*D;}
    z value(const Aff& f) const{
        return big(f.a)*X+big(f.b)*Y+big(f.c)*D;
    }
};
using Point=shared_ptr<Vertex>;
using Poly=vector<Point>;
// An upper enclosure for the interpolated ratio signals is subtracted
// from B. After multiplication by 4*U*S*x*y this leaves A*x*x+C*x*y.
struct Sector{
    q top,bot,z0,z1,w0,w1;
    z B;
    i64 U,S,M;
    int idx,shift;
    unsigned long nodes=0,edges=0,radial=0;
    z scale;
    const vector<Term>& terms;
    Sector(const vector<Term> &v):terms(v){}
    Line prices(const q& s) const{
        q a=z0+s*w0,b=z1+s*w1;
        q h=(b-a)*16;
        q A=-4*U*S*h/top;
        q c=4*U*S*(B-a+h-(b>a ? q((b-a)*17/2048):q(0)));
        z d=lcm(A.get_den(),c.get_den());
        return {A.get_num()*(d/A.get_den()),c.get_num()*(d/c.get_den()),d};
    }
    Point point(const z& x,const z& y,const z& d) const{
        return make_shared<Vertex>(x,y,d,scale,U);
    }
    // Return the lowest and highest relevant linear branch at a vertex.
    // At an exact positive knot floor and ceil-minus-one differ by one.
    // Fixed point intervals contain the exact values. Use GMP near integers.
    inline i64 branch(const Term& e,const Vertex &p,i64& hi)const{
        i64 k=i64(1)<<shift;
        i64 r=e.a*p.x+e.b*p.y+(e.c?k/2:0);
        i64 err=abs(e.a)+abs(e.b);
        if(r<k-err)return hi=0;
        i64 d=(r&(k-1));
        if(d>err && d<k-err)return hi=(r>>shift);
        z num=e.a*p.X+e.b*p.Y+e.c*p.D, den=U*p.D;
        if(num<den)return hi=0;
        z u,rem;
        mpz_fdiv_qr(u.get_mpz_t(),rem.get_mpz_t(),num.get_mpz_t(),den.get_mpz_t());
        assert(u.fits_slong_p());
        i64 value=u.get_si();
        hi=value-(rem==0);
        return value;
    }
    void divide(const Poly &p,const Line &l,Poly &pos,Poly &neg)const{
        auto prev=p.back();
        z u=prev->dot(l);
        bool plus=false,minus=false;
        for(auto now:p){
            z v=now->dot(l);
            if(sgn(v)*sgn(u)<0){
                auto t=point(v*prev->X-u*now->X,v*prev->Y-u*now->Y,v*prev->D-u*now->D);
                pos.push_back(t);neg.push_back(t);
            }
            if(v>=0)pos.push_back(now);
            if(v<=0)neg.push_back(now);
            plus|=v>0; minus|=v<0;
            prev=now;u=v;
        }
        assert(plus && minus && min(pos.size(),neg.size())>=3);
    }
    struct Gap { i128 cost=0; int index=-1; i64 r=0; };
    static constexpr int capacity=128;
    void descend(const Poly& p,const vector<int>& work,Aff fixed,int depth){
        ++nodes;
        const int n=int(p.size());
        assert(n>=3 && n<=capacity && depth<=1000);
        Aff shared;
        Aff per[capacity];
        Gap maxgap[capacity];
        vector<int> left;left.reserve(work.size());
        for(int idx:work){
            const Term& e=terms[idx];
            i64 r[capacity],s[capacity];
            i64 l=LONG_MAX,h=0;
            for(int i=0;i<n;++i){
                r[i]=branch(e,*p[i],s[i]);
                h=max(h,s[i]);
                l=min(l,r[i]);
            }
            if(h<=l){
                // Every point lies on the closure of the same branch.
                if(l)fixed.plus(e,l);
                continue;
            }
            left.push_back(idx);
            if(e.h<0){
                for(int i=0;i<n;++i)if(r[i])per[i].plus(e,r[i]);
            }else{
                i64 mid=(l+h)/2;
                shared.plus(e,mid);
                for(int i=0;i<n;++i){
                    // This score chooses a line to split. Only exact interval
                    // and endpoint computations can certify an edge.
                    i64 d=max(mid-r[i],s[i]-mid);
                    if(d>0){
                        i128 score=i128(e.h)*d*d;
                        if(score>maxgap[i].cost)maxgap[i]={score,idx,mid};
                    }
                }
            }
        }
        vector<z> value(n);
        q sl=p.front()->low,su=p.front()->high;
        Point first=p.front(),last=first;
        for(int i=0;i<n;++i){
            const auto &v=*p[i];
            Aff f{fixed.a+shared.a+per[i].a,fixed.b+shared.b+per[i].b,fixed.c+shared.c+per[i].c};
            value[i]=v.value(f);
            sl=min(sl,v.low);su=max(su,v.high);
            if(v.X*first->D<first->X*v.D)first=p[i];
            if(v.X*last->D>last->X*v.D)last=p[i];
        }
        const bool use=(w0!=0 || w1!=0);
        for(int test=0;test<1+int(use);++test){
            const auto [A,C,d]=prices(test?su:sl);
            for(int i=0;i<n;++i){
                int j=i?i-1:n-1;
                const auto &v=*p[i],&u=*p[j];
                z f=d*value[i],g=d*value[j];
                z a=v.X*(A*v.X+C*v.Y)+v.D*f;
                z c=u.X*(A*u.X+C*u.Y)+u.D*g;
                if(a>=0 && c>=0){
                    z b=2*A*v.X*u.X+C*(v.X*u.Y+v.Y*u.X)+f*u.D+g*v.D;
                    if(b>=0 || b*b<=4*a*c)continue;
                }
                // Failure is only a request for refinement.
                Gap pick=maxgap[i].cost>maxgap[j].cost?maxgap[i]:maxgap[j];
                if(pick.index<0 && a>=0 && c>=0){
                    for(int k:left){
                        const auto &e=terms[k];
                        if(e.h>=0)continue;
                        i64 h1,h2;
                        i64 l1=branch(e,v,h1),l2=branch(e,u,h2);
                        i64 l=min(l1,l2),h=max(h1,h2);
                        if(h>l){
                            i128 score=-i128(e.h)*(h-l)*(h-l);
                            if(score>pick.cost)pick={score,k,(l+h)/2};
                        }
                    }
                }
                Line line;
                if(pick.index>=0){
                    const Term &e=terms[pick.index];
                    line={z(e.a),z(e.b),z(U*(pick.r+1)-e.c)};
                }else if(use && first->X*last->D*10000001<last->X*first->D*10000000){
                    line={2*first->D*last->D,0,first->X*last->D+first->D*last->X};
                    ++radial;
                }else{
                    cerr<<"Failed comparison in sector "<<idx<<" at edge "
                        <<v.X<<" "<<v.Y<<" "<<v.D<<" to "<<u.X<<" "<<u.Y<<" "<<u.D<<"\n";
                    exit(2);
                }
                Poly P,Q;divide(p,line,P,Q);
                descend(P,left,fixed,depth+1);descend(Q,left,fixed,depth+1);
                return;
            }
        }
        edges+=n*(1+int(use));
    }
    void run(const q& lower){
        vector<int> indices;
        // Bound every long and signed 128-bit calculation before starting.
        assert(M>0 && M<=65536 && U>=2 && U<=100000000 && U%2==0 && S>=1 && S<=1000000);
        assert(4*z(U)*S<=LONG_MAX);
        shift=57;
        z total=0;
        for(const auto &e:terms){
            indices.push_back(int(indices.size()));
            assert(e.c==0 || e.c==U/2);
            z ab=abs(z(e.a))+abs(z(e.b));
            assert(ab>0 && ab<=1000000000);
            z m=ab*M/U+2;
            assert(2*m<=LONG_MAX && U*(m+1)<=LONG_MAX);
            total+=abs(z(e.h))*m*(ab+U*(m+1)+m);
            while(shift>0 && ab*M*(z(1)<<shift)>z(U)*(z(1)<<60))--shift;
        }
        assert(total<(z(1)<<124) && shift>=25);
        scale=z(1)<<shift;
        auto endpoint=[&](q t,q r){
            if(r==0)return point(t.get_num(),0,t.get_den());
            return point(t.get_num()*r.get_num(),t.get_num()*r.get_den(),t.get_den()*r.get_num());
        };
        assert(top>=1 && (bot==0 || bot>top) && lower>0 && lower<M);
        descend({endpoint(lower,top),endpoint(q(M),top),endpoint(q(M),bot),endpoint(lower,bot)},indices,Aff{},0);
        cout<<idx<<" "<<M<<" "<<nodes<<" "<<edges<<" "<<radial<<endl;
    }
};
int main(){
    i64 U,S,count,J;
    z B;
    q lower;
    cin>>U>>S>>B>>lower>>count>>J;
    assert(cin && count>=1 && count<10000000 && J>=1);
    Aff::U=U;
    vector<Term> at(count);
    for(auto &e:at)cin>>e.a>>e.b>>e.c>>e.h;
    for(int j=0;j<J;++j){
        Sector s(at);s.U=U;s.S=S;s.B=B;
        cin>>s.idx>>s.M>>s.top>>s.bot>>s.z0>>s.z1>>s.w0>>s.w1;
        assert(cin);
        s.run(lower);
    }
}
