```python
import subprocess
import tempfile
from pathlib import Path
from math import isqrt

bench = [k for k in range(222) if isqrt(1 + 24*k)**2 == 1 + 24*k]
print("benchmark indices:", bench, flush=True)
assert len(bench) == 24

# Exact join instead of visiting every triple (i,j,D). Fix D and the endpoint
# index w. An interior offset i has index b = wi/D - i(D-i)/q. Since
# 0 < i(D-i)/q <= 221/256 < 1, b MUST be floor(wi/D).
# Write D=gv, w=gu, gcd(u,v)=1. Then q=v*h since D | wq, and
# h = i(D-i)/(ui mod v). A zero remainder gives no candidate.
# Two different i producing the same h reconstruct one four-root seed:
# q=v*h, 2x=u*h-D. This enforces the gcd-divisor and linear congruence
# conditions together, without factoring the gcd for each triple.
src = r"""
#include <bits/stdc++.h>
using namespace std;
using ll = long long;
using Z = __int128_t;
constexpr ll OLD = 116400000;
string dec(Z x) {
    if (x < 0) return "-" + dec(-x);
    string s;
    do { s += char('0' + x%10); x /= 10; } while (x);
    reverse(s.begin(),s.end()); return s;
}
ll root(Z n) {
    static const unsigned long long mask = [] {
        unsigned long long m=0;
        for(int i=0;i<64;i++) m |= 1ULL << (i*i%64);
        return m;
    }();
    if(n<0 || !(mask >> (int(n&63)) & 1)) return -1;
    ll y=(ll)sqrtl((long double)n);
    while(Z(y)*y>n) --y;
    while(Z(y+1)*(y+1)<=n) ++y;
    return Z(y)*y==n ? y : -1;
}
bool enough(ll q) {
    if(q<=1536) return true;
    int e=__builtin_ctzll(q);
    q >>= e;
    int bits = e>=3 ? 2 : e==2 ? 1 : 0;
    for(ll p=3;p*p<=q;p+=2) if(q%p==0) {
        if(++bits>=5) return true;
        do q/=p; while(q%p==0);
    }
    return bits+(q>1)>=5;
}
struct Record { int hits=0; ll q=0,x=0; int D=0,w=0; Z a=0; };
Record best[3];
set<ll> mods, beyond;
ll seeds=0, endpointSeeds=0, maxq=0;
void test(ll q,ll x,int D,int w,int multiplicity) {
    seeds += ll(multiplicity)*(multiplicity-1)/2;
    ++endpointSeeds;
    mods.insert(q); maxq=max(maxq,q);
    if(q>OLD) beyond.insert(q);
    int band = q<=1536 ? 0 : q<=OLD ? 1 : 2;
    const int low=w-221;
    int pref[445]={};
    ll roots[445];
    Z xx=Z(x)*x;
    for(int k=low;k<=221;k++) {
        int j=k-low;
        roots[j]=root(xx+Z(k)*q);
        pref[j+1]=pref[j]+(roots[j]>=0);
    }
    for(int s=low;s<=0;s++) {
        int j=s-low, hits=pref[j+222]-pref[j];
        if(hits>best[band].hits)
            best[band]={hits,q,x,D,w,xx+Z(s)*q};
        if(hits>=25) {
            cout<<"WIN N=222 q="<<q<<" a="<<dec(xx+Z(s)*q)<<" (index,root):";
            for(int t=0;t<222;t++) if(roots[j+t]>=0)
                cout<<" ("<<t<<","<<roots[j+t]<<")";
            cout<<endl; exit(0);
        }
    }
}
void progress(int D) {
    cout<<"completed D="<<D<<" contiguous_bound="<<64LL*D*D/221
        <<" primitive_four_root_seeds="<<seeds<<" endpoint_seeds="<<endpointSeeds
        <<" moduli="<<mods.size()<<" max_q="<<maxq<<" moduli_beyond_old="<<beyond.size()<<"\n";
    for(int band=0;band<3;band++) if(best[band].hits) {
        auto z=best[band];
        cout<<" band="<<band<<" best_hits="<<z.hits<<" q="<<z.q
            <<" a="<<dec(z.a)<<" seed_x,D,w="<<z.x<<","<<z.D<<","<<z.w<<"\n";
    }
    cout<<flush;
}
int main() {
    const int H=28000;
    auto start=chrono::steady_clock::now();
    vector<unsigned> hs, product(H);
    for(int D=3;D<=H;D++) {
        ll bound=(64LL*D*D+220)/221;
        for(int i=1;i<D;i++) product[i]=unsigned(i)*(D-i);
        for(int w=3;w<=221;w++) {
            int g=gcd(D,w), v=D/g, u=w/g;
            if(v==1) continue;
            unsigned hmin=(bound+v-1)/v;
            int first=D/w+1, k=u*first%v, step=u%v;
            hs.clear();
            for(int i=first;i<D;i++) {
                unsigned n=product[i];
                if(k && n>=unsigned(k)*hmin && n%unsigned(k)==0)
                    hs.push_back(n/unsigned(k));
                k+=step;
                if(k>=v) k-=v;
            }
            if(hs.size()<2) continue;
            sort(hs.begin(),hs.end());
            for(size_t l=0,r;l<hs.size();l=r) {
                for(r=l+1;r<hs.size() && hs[r]==hs[l];r++);
                if(r-l<2) continue;
                ll h=hs[l], q=v*h, twice=u*h-D;
                if(twice<0 || (twice&1)) continue;
                ll x=twice/2;
                if(gcd(q,x)!=1 || !enough(q)) continue;
                assert(q>=bound && Z(D)*(2*Z(x)+D)==Z(w)*q);
                test(q,x,D,w,int(r-l));
            }
        }
        if(D==160) {
            assert(seeds==913 && mods.size()==116 && maxq==12792);
            assert(best[0].hits==24 && best[1].hits==13);
        }
        bool stop=chrono::duration<double>(chrono::steady_clock::now()-start).count()>240;
        if(D==160 || D==1000 || D%4000==0 || D==H || stop) progress(D);
        if(stop) break;
    }
    if(!beyond.empty()) {
        cout<<"first distinct realized q beyond old:";
        int i=0; for(ll q:beyond) {cout<<" "<<q; if(++i==16) break;}
        cout<<"\n";
    }
}
"""
with tempfile.TemporaryDirectory() as work:
    exe = str(Path(work) / "four_offsets")
    subprocess.run(["g++", "-std=c++17", "-O3", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    subprocess.run([exe], check=True)
```
