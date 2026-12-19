```python
from pathlib import Path
from collections import Counter
import subprocess
import numpy as np

work = Path("/home/runner/work/_temp/w/translate33-yxk1vhku")
survivors = np.load(work / "survivors.npy")
src = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;

using U = uint32_t;
using L = uint64_t;
struct RNG {
    L s;
    U next() {
        s ^= s >> 12; s ^= s << 25; s ^= s >> 27;
        return (s * 2685821657736338717ULL) >> 32;
    }
    int pick(int n) { return next() % n; }
};
int top(U x) { return 31 - __builtin_clz(x); }
void insert(U *p, U x) {
    while (x) {
        int i = top(x);
        if (!p[i]) { p[i] = x; return; }
        x ^= p[i];
    }
}
struct Projection {
    U tab[4][16];
    int j[3], n;
    U image(U x) const {
        return tab[0][x&15] ^ tab[1][(x>>4)&15] ^
               tab[2][(x>>8)&15] ^ tab[3][x>>12];
    }
    void build(const U *p, int k) {
        U im[16] = {};
        for (int i=0; i<k; ++i) {
            if (!p[i]) im[i] = 1U << i;
            else {
                U z = p[i] ^ (1U << i);
                while (z) {
                    int d = __builtin_ctz(z);
                    im[i] ^= im[d]; z &= z-1;
                }
            }
        }
        for (int h=0; h<4; ++h) {
            tab[h][0] = 0;
            for (int x=1; x<16; ++x)
                tab[h][x] = tab[h][x&(x-1)] ^ im[4*h+__builtin_ctz((U)x)];
        }
    }
    int missing(const array<U,3>& v) const {
        U a = image(v[j[0]]);
        if (n==1) return !a;
        U b = image(v[j[1]]);
        if (n==2) return 2 - int(a||b) - int(a&&b&&a!=b);
        U c = image(v[j[2]]);
        if (!a) return 3 - int(b||c) - int(b&&c&&b!=c);
        if (!b || b==a) return 2 - int(c&&c!=a);
        return !(c && c!=a && c!=b && c!=(a^b));
    }
};
struct Search {
    RNG rng;
    int k, nv, ne, b, maxfiber, numB;
    U mask, pairmask;
    int orderB[10], var[33][16], layer[33][16];
    array<U,3> col[33];
    Search(L B, bool freecols, L seed) : rng{(seed^B^0x25a497debc32018dULL)|1ULL} {
        k=__builtin_popcountll(B); mask=(1U<<k)-1;
        nv=ne=freecols?33:11;
        for (int e=0; e<ne; ++e) {
            int m=0;
            for (int t=0; t<33; ++t) if ((B>>t)&1) {
                int a=(t+(freecols?e:12*e))%33;
                var[e][m]=freecols?a:a%11;
                layer[e][m++]=freecols?0:a%3;
            }
        }
        int occ[33]={}, used=0, triple=0;
        for (int i=0;i<k;++i) ++occ[var[0][i]];
        maxfiber=0;
        for (int i=0;i<nv;++i) {
            used+=(occ[i]>0); triple+=(occ[i]==3);
            maxfiber=max(maxfiber,occ[i]);
        }
        numB=0;
        if (freecols) orderB[numB++]=-1;
        else {
            for (int z=0;2*z<=k;++z)
                if (triple<=k-2*z && k-2*z<=used) orderB[numB++]=z;
            stable_sort(orderB,orderB+numB,[&](int a,int d){
                if (!a && maxfiber==1) return d!=0;
                if (!d && maxfiber==1) return false;
                return abs(3*a-k)<abs(3*d-k);
            });
        }
    }
    U T(U x) const {
        U a=x&pairmask, d=(x>>1)&pairmask;
        return (x&~(pairmask*3)) | d | ((a^d)<<1);
    }
    array<U,3> orbit(U x) const {
        if (b<=0) return {x,x,x};
        U y=T(x); return {x,y,T(y)};
    }
    bool allowed(U x) const {
        if (!x) return false;
        U moved=pairmask*3;
        return (maxfiber<2 || (x&moved)) && (maxfiber<3 || (x&~moved));
    }
    int defect(int e) const {
        U p[16]={};
        for (int i=0;i<k;++i) insert(p,col[var[e][i]][layer[e][i]]);
        int d=0;
        for (int i=0;i<k;++i) d+=!p[i];
        return d;
    }
    int circuitVariable(int e) {
        U p[16]={}, support[16]={};
        for (int i=0;i<k;++i) {
            U x=col[var[e][i]][layer[e][i]], s=1U<<i;
            while (x) {
                int d=top(x);
                if (!p[d]) { p[d]=x; support[d]=s; break; }
                x^=p[d]; s^=support[d];
            }
            if (!x) {
                int r=rng.pick(__builtin_popcount(s));
                while (r--) s&=s-1;
                return var[e][__builtin_ctz(s)];
            }
        }
        abort();
    }
    bool solve(int restarts,int steps,int offset) {
        for (int r=0;r<restarts && numB;++r) {
            b=orderB[(offset+r)%numB];
            pairmask=0;
            for (int i=0;i<b;++i) pairmask|=1U<<(2*i);
            for (int i=0;i<nv;++i) {
                U x;
                do { x=rng.next()&mask; } while (!allowed(x));
                col[i]=orbit(x);
            }
            for (int it=0;it<=steps;++it) {
                int bad[33], nbad=0;
                for (int e=0;e<ne;++e) if (defect(e)) bad[nbad++]=e;
                if (!nbad) return true;
                if (it==steps) break;
                int v=circuitVariable(bad[rng.pick(nbad)]);
                Projection pro[33];
                int np=0;
                for (int e=0;e<ne;++e) {
                    bool hit=false;
                    for (int i=0;i<k;++i) hit |= var[e][i]==v;
                    if (!hit) continue;
                    auto &p=pro[np++];
                    p.n=0;
                    U base[16]={};
                    for (int i=0;i<k;++i) {
                        if (var[e][i]==v) p.j[p.n++]=layer[e][i];
                        else insert(base,col[var[e][i]][layer[e][i]]);
                    }
                    p.build(base,k);
                }
                int best=1000, ties=0;
                U choice=col[v][0];
                int count=k<=5?(int)mask:36;
                for (int i=0;i<count;++i) {
                    U x=k<=5?U(i+1):rng.next()&mask;
                    if (!allowed(x) || x==col[v][0]) continue;
                    auto o=orbit(x);
                    int cost=0;
                    for (int p=0;p<np && cost<=best;++p) cost+=pro[p].missing(o);
                    if (cost<best) { best=cost; choice=x; ties=1; }
                    else if (cost==best && !rng.pick(++ties)) choice=x;
                }
                col[v]=orbit(choice);
            }
        }
        return false;
    }
};

int main(int argc,char**argv) {
    bool freecols=atoi(argv[1]);
    int restarts=atoi(argv[2]), steps=atoi(argv[3]), offset=atoi(argv[4]);
    L seed=strtoull(argv[5],nullptr,10);
    int seconds=atoi(argv[6]);
    auto start=chrono::steady_clock::now();
    int tried=0, ok=0;
    L B;
    while (cin>>B) {
        if (chrono::steady_clock::now()-start>chrono::seconds(seconds)) break;
        Search s(B,freecols,seed);
        if (s.solve(restarts,steps,offset)) {
            cout<<B<<' '<<s.b;
            for (int t=0;t<33;++t)
                cout<<' '<<s.col[freecols?t:t%11][freecols?0:t%3];
            cout<<'\n';
            ++ok;
        }
        ++tried;
    }
    cerr<<"attempted "<<tried<<" certified "<<ok<<"\n";
}
"""
(work / "basis.cpp").write_text(src)
exe = work / "basis"
subprocess.run(["c++", "-std=c++17", "-O3", "-DNDEBUG", str(work/"basis.cpp"),
                "-o", str(exe)], check=True)
masks = sorted(int(r[0]) for r in survivors)
archive = work / "bases-first.txt"
with archive.open("w") as out:
    p = subprocess.run([str(exe), "0", "4", "64", "0", "330021", "184"],
                       input="\n".join(map(str,masks)), text=True, stdout=out,
                       stderr=subprocess.PIPE, check=True)
print(p.stderr.strip())

def verify(B, cols):
    pts = [i for i in range(33) if B>>i & 1]
    k = len(pts)
    assert len(cols)==33 and all(0 < x < 1<<k for x in cols)
    for t in range(33):
        piv = {}
        for i in pts:
            v = cols[(i+t)%33]
            while v and v.bit_length() in piv:
                v ^= piv[v.bit_length()]
            assert v, (B,t)
            piv[v.bit_length()] = v

done = set()
with archive.open() as f:
    for line in f:
        B,b,*cols = map(int,line.split())
        assert B not in done and 0 <= 2*b <= B.bit_count()
        verify(B,cols)
        done.add(B)
assert done <= set(masks)
left = [B for B in masks if B not in done]
(work / "left-first.txt").write_text("".join(f"{B}\n" for B in left))
print("Verified full 33-shift certificates:", len(done), "remaining:", len(left))
print("Remaining by k:", sorted(Counter(B.bit_count() for B in left).items()))
print("First remaining masks:", left[:20])
print("Saved full matrices:", archive)
```
