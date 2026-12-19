```python
import math
import os
import shutil
import subprocess
import tempfile

cpp = r"""
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
using U = uint32_t;
using L = uint64_t;
constexpr U FULL = (1u << 31) - 1;
int pc(U x) { return __builtin_popcount(x); }
int hi(U x) { return 31 - __builtin_clz(x); }
U rot(U x) { return ((x << 1) & FULL) | (x >> 30); }
U leastrot(U x) {
    U m = x;
    for (int i=1; i<31; ++i) { x=rot(x); m=min(m,x); }
    return m;
}

U permute_byte[31][4][256];
vector<L> seen(1u << 23); // Every necklace of weight <=15 has two adjacent zeros.
int word[32];
vector<array<U,31>> cyclic[16];

struct Span {
    U row[15]{};
    int rank=0;
    U reduce(U x) const {
        while (x) {
            U p=row[hi(x)];
            if (!p) break;
            x ^= p;
        }
        return x;
    }
    bool add(U x) {
        x=reduce(x);
        if (!x) return false;
        row[hi(x)]=x;
        ++rank;
        return true;
    }
    U normal(int k) const {
        assert(rank==k-1);
        U h=0;
        for (int i=0; i<k; ++i)
            if (!row[i] || __builtin_parity(h & row[i])) h |= 1u<<i;
        return h;
    }
};

bool basis(U b, const array<U,31>& col) {
    Span s;
    while (b) {
        int i=__builtin_ctz(b);
        if (!s.add(col[i])) return false;
        b &= b-1;
    }
    return true;
}
void verify(U b, const array<U,31>& col) {
    for (int t=0; t<31; ++t, b=rot(b)) assert(basis(b,col));
}
void init() {
    for (int a=1; a<31; ++a)
        for (int j=0; j<4; ++j)
            for (int z=1; z<256; ++z) {
                int i=8*j+__builtin_ctz((U)z);
                permute_byte[a][j][z]=permute_byte[a][j][z&(z-1)]
                                      | (i<31 ? 1u<<(a*i%31) : 0u);
            }
    U powx[31], x=1, used=0;
    for (int i=0; i<31; ++i) {
        powx[i]=x;
        x <<= 1;
        if (x&32) x ^= 0x25; // x^5+x^2+1
    }
    assert(x==1);
    vector<int> reps;
    for (int a=1; a<31; ++a) if (!(used&(1u<<a))) {
        reps.push_back(a);
        int j=a;
        do { used |= 1u<<j; j=2*j%31; } while (j!=a);
    }
    assert(reps.size()==6);
    for (U m=0; m<64; ++m) for (int one=0; one<=1; ++one) {
        int k=5*pc(m)+one;
        if (!k || k>15) continue;
        array<U,31> c{};
        for (int i=0; i<31; ++i) {
            int p=one;
            c[i]=one;
            for (int j=0; j<6; ++j) if (m&(1u<<j)) {
                c[i] |= powx[i*reps[j]%31] << p;
                p+=5;
            }
        }
        cyclic[k].push_back(c);
    }
}

struct RNG {
    U x;
    U next() { x ^= x<<13; x ^= x>>17; x ^= x<<5; return x; }
};
int unrestricted(U b, int k, array<U,31>& col) {
    int inc[31][15]{};
    for (int j=0; j<31; ++j) {
        int d=0;
        for (int i=0; i<31; ++i) if (b&(1u<<i))
            inc[j][d++]=(j+31-i)%31;
        assert(d==k);
    }
    RNG rng{b^0x9e3779b9u};
    for (int attempt=1; attempt<=32; ++attempt) {
        Span s[31]{};
        int order[31];
        for (int i=0; i<31; ++i) order[i]=i;
        for (int i=30; i>0; --i) swap(order[i],order[rng.next()%(i+1)]);
        bool ok=true;
        for (int j:order) {
            U eq[15]{};
            for (int d=0; d<k && ok; ++d) {
                const Span &v=s[inc[j][d]];
                if (v.rank!=k-1) continue;
                U e=(v.normal(k)<<1)|1u; // the new column must satisfy h.c=1
                while (e>1) {
                    int i=hi(e)-1;
                    if (!eq[i]) { eq[i]=e; e=0; break; }
                    e ^= eq[i];
                }
                if (e==1) ok=false;
            }
            if (!ok) break;
            bool found=false;
            for (int trial=0; trial<64 && !found; ++trial) {
                U c=rng.next()&((1u<<k)-1);
                for (int i=0; i<k; ++i)
                    if (eq[i] && __builtin_parity(c&(eq[i]>>1))!=int(eq[i]&1))
                        c ^= 1u<<i;
                found=true;
                for (int d=0; d<k; ++d)
                    if (!s[inc[j][d]].reduce(c)) { found=false; break; }
                if (found) {
                    col[j]=c;
                    for (int d=0; d<k; ++d) assert(s[inc[j][d]].add(c));
                }
            }
            if (!found) { ok=false; break; }
        }
        if (ok) { verify(b,col); return attempt; }
    }
    return 0;
}

struct Stats {
    L aff=0, labeled=0, mean=0, cyc=0, other=0, open=0;
    int max_attempt=0;
} st[16];
struct Left { U b,h; int k; };
vector<Left> remaining;
L digest=14695981039346656037ull;
void record(U b,const array<U,31>& c) {
    digest=(digest^b)*1099511628211ull;
    for (U x:c) digest=(digest^x)*1099511628211ull;
}
void visit(U b,int k) {
    assert(b<(1u<<29));
    if ((seen[b>>6]>>(b&63))&1) return;
    auto &s=st[k];
    ++s.aff;
    int necklaces=0;
    for (int a=1; a<31; ++a) {
        U y=0;
        for (int j=0; j<4; ++j)
            y |= permute_byte[a][j][(b>>(8*j))&255];
        U v=leastrot(y);
        assert(v>=b && v<(1u<<29));
        L bit=1ull<<(v&63);
        if (!(seen[v>>6]&bit)) { seen[v>>6]|=bit; ++necklaces; }
    }
    s.labeled+=necklaces*(k?31:1);
    if (!k) { ++s.mean; return; }
    // H = h/2^k, unchanged on taking complements. For r>=3,
    // r H/(r-1) <= 3 H/2. Sizes r<=2 use the supplied two-star result.
    U h=0,y=b;
    for (int t=1; t<31; ++t) { y=rot(y); h+=1u<<pc(b&y); }
    if (3*h<=2u*(1u<<k)) { ++s.mean; return; }
    for (const auto &c:cyclic[k]) if (basis(b,c)) {
        verify(b,c); record(b,c); ++s.cyc; return;
    }
    array<U,31> c{};
    int a=unrestricted(b,k,c);
    if (a) {
        record(b,c); ++s.other; s.max_attempt=max(a,s.max_attempt); return;
    }
    ++s.open;
    remaining.push_back({b,h,k});
}
void gen(int t,int p,U b,int k) {
    if (k>15) return;
    if (t==32) { if (31%p==0) visit(b,k); return; }
    int z=word[t-p];
    word[t]=z; gen(t+1,p,(b<<1)|z,k+z);
    if (!z) { word[t]=1; gen(t+1,t,(b<<1)|1,k+1); }
}
int main() {
    init(); gen(1,1,0,0);
    for (int k=0; k<=15; ++k) {
        auto &s=st[k];
        cout<<"ROW "<<k<<" "<<s.aff<<" "<<s.labeled<<" "<<s.mean<<" "
            <<s.cyc<<" "<<s.other<<" "<<s.open<<" "<<s.max_attempt<<"\n";
    }
    cout<<"certificate_digest "<<digest<<"\n";
    for (auto v:remaining)
        cout<<"LEFT "<<v.k<<" "<<v.b<<" "<<v.h<<" "
            <<(4*v.h>3u*(1u<<v.k) ? "r>=4 needs filtering" : "only r=3")<<"\n";
}
"""
with tempfile.TemporaryDirectory() as d:
    exe = os.path.join(d, "enumerate31")
    cc = shutil.which("g++") or shutil.which("clang++") or "c++"
    subprocess.run([cc, "-O3", "-march=native", "-std=c++17", "-x", "c++",
                    "-", "-o", exe], input=cpp, text=True, check=True)
    out = subprocess.check_output([exe], text=True, timeout=270)
print("k affine_reps labeled_sets trivial_or_mean cyclic_basis unrestricted_basis unresolved max_successful_attempt")
for line in out.splitlines():
    if line.startswith("ROW "):
        k, reps, labeled, mean, cyc, other, left, tries = map(int, line.split()[1:])
        assert labeled == math.comb(31, k)
        assert reps == mean + cyc + other + left
        print(k, reps, labeled, mean, cyc, other, left, tries)
    else:
        print(line)
```
