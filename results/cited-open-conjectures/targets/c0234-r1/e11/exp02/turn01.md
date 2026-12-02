```python
import os
import shutil
import subprocess
import tempfile

# Polynomials in s are packed in base 8, constant coefficient first.
# Field elements use coefficient bits modulo t^3+t+1.
src = r"""
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <utility>
#include <vector>
using U = uint64_t;
using namespace std;

U xt(U a) {
    U hi = a & 0x4924924924924924ULL;
    return ((a ^ hi) << 1) ^ ((hi >> 2) * 3);
}
U scale(U a, unsigned k) {
    if (k < 2) return k ? a : 0;
    U b = xt(a);
    return ((k&1) ? a : 0) ^ ((k&2) ? b : 0) ^ ((k&4) ? xt(b) : 0);
}
U mul(U a, U b) {
    U v = 0;
    for (; b; b >>= 3, a <<= 3) v ^= scale(a, b&7);
    return v;
}
int bit(U a) { return 63 - __builtin_clzll(a); }
int deg(U a) { return a ? bit(a)/3 : -1; }
U digit(U a, int j) { return (a >> (3*j)) & 7; }
U mon(int j) { return U(1) << (3*j); }
U inv8[8], sqtab[512];
U sq(U a) {
    U v = 0;
    for (int j=0; a; j+=18, a>>=9) v ^= sqtab[a&511] << j;
    return v;
}
pair<U,U> qr(U a, U b) { // b monic
    int n = deg(b), j;
    U q = 0;
    while ((j=deg(a)) >= n) {
        U c = digit(a,j);
        q ^= c << (3*(j-n));
        a ^= scale(b,c) << (3*(j-n));
    }
    return {q,a};
}
U remp(U a, U b) { return qr(a,b).second; }
U powp(U a, unsigned k, U b) {
    U v = 1;
    a = remp(a,b);
    while (k) {
        if (k&1) v = remp(mul(v,a),b);
        k >>= 1;
        if (k) a = remp(sq(a),b);
    }
    return v;
}
U si(U f) { return scale(f>>3, inv8[f&7]); } // inverse of s modulo f
U F(U d) { return 1 ^ (d<<24) ^ (sq(d)<<3); }

// Test the absolute trace and return one root d=s^7 Y for an irreducible f.
bool prime_root(U f, U& d) {
    int N = 3*deg(f);
    U a = powp(si(f),15,f), v=a, tr=0, half=0;
    for (int j=0; j<N; ++j) {
        tr ^= v;
        if (!(j&1)) half ^= v;
        v = remp(sq(v),f);
    }
    assert(v==a && tr<=1);
    if (tr) return false;
    U y=0;
    if (N&1) y=half;
    else {
        U piv[21]={}, pre[21]={};
        for (int i=0;i<N;++i) {
            U w=U(1)<<i, r=remp(sq(w),f)^w;
            while (r) {
                int j=bit(r);
                if (!piv[j]) { piv[j]=r; pre[j]=w; break; }
                r ^= piv[j]; w ^= pre[j];
            }
        }
        for (U r=a; r;) {
            int j=bit(r);
            assert(piv[j]);
            r ^= piv[j]; y ^= pre[j];
        }
    }
    assert((remp(sq(y),f)^y)==a);
    d=remp(mul(remp(mon(7),f),y),f);
    return true;
}

// Store the entire matrix as [[A,zH],[zE,D]], s=z^2.
// Remove the last lower shear, then the preceding upper shear.
bool peel(U b, U d, U e, array<int,30>& word) {
    U D=1^(d<<24), A=D^mon(15), H=b<<21, E=e<<21;
    for (int j=15;j>=1;--j) {
        U a=digit(A,j), h=digit(H,j-1);
        if (!a || !h) return false;
        U k=scale(a,inv8[h]);
        word[2*j-1]=k;
        A ^= scale(H,k)<<3; E ^= scale(D,k);
        a=digit(A,j-1);
        if (!a) return false;
        k=scale(h,inv8[a]);
        word[2*j-2]=k;
        H ^= scale(A,k); D ^= scale(E,k)<<3;
    }
    return A==1 && !H && !E && D==1;
}

int main() {
    for (int a=1;a<8;++a) for (int b=1;b<8;++b)
        if (scale(a,b)==1) inv8[a]=b;
    for (int a=0;a<512;++a)
        for (int j=0;j<3;++j) {
            U c=digit(a,j);
            sqtab[a] ^= scale(c,c)<<(6*j);
        }

    // Every reducible of degree <=7 has a least prime factor of degree <=3.
    vector<unsigned> spf(2*mon(7));
    for (int m=1;m<=3;++m) for (U f=mon(m);f<2*mon(m);++f)
        if (!spf[f]) for (int t=m;t<=7-m;++t)
            for (U g=mon(t);g<2*mon(t);++g) {
                U b=mul(g,f);
                if (!spf[b]) spf[b]=f;
            }

    vector<vector<U>> roots(2*mon(6));
    U all=0, admissible=0, tested=0, passed=0;
    array<U,128> hist{}, successes{};
    for (int n=1;n<=7;++n) {
        U primes=0, split=0;
        for (U b=mon(n);b<2*mon(n);++b) {
            if (!(b&7)) continue;
            if (n==7) ++all;
            vector<U> r;
            U f=spf[b];
            if (!f) {
                ++primes;
                U d;
                if (!prime_root(b,d)) continue;
                ++split;
                if (n==1) cout<<"admissible linear root "<<(b&7)<<'\n';
                r={d,d^remp(mon(7),b)};
            } else {
                U g=b,h=1;
                while (g!=1) {
                    auto p=qr(g,f);
                    if (p.second) break;
                    g=p.first; h=mul(h,f);
                }
                if (g==1) {
                    U prev=qr(b,f).first;
                    if (roots[prev].empty()) continue;
                    U d=roots[prev][0];
                    auto p=qr(F(d),prev);
                    assert(!p.second);
                    U t=remp(mul(remp(p.first,f),powp(si(f),8,f)),f);
                    d ^= mul(prev,t);
                    // The other Hensel lift differs by s^7 modulo b.
                    r={d,d^remp(mon(7),b)};
                } else {
                    if (roots[g].empty() || roots[h].empty()) continue;
                    // h is f-primary; Euler's formula gives g^{-1} mod h.
                    unsigned phi=mon(deg(h))-mon(deg(h)-deg(f));
                    U ig=powp(g,phi-1,h);
                    assert(remp(mul(g,ig),h)==1);
                    for (U x:roots[g]) for (U y:roots[h]) {
                        U t=remp(mul(remp(x^y,h),ig),h);
                        r.push_back(x^mul(g,t));
                    }
                }
            }
            if (n<7) {
                for (U d:r) assert(deg(d)<n && !remp(F(d),b));
                roots[b]=move(r);
                continue;
            }
            ++admissible;
            assert(r.size()<hist.size());
            ++hist[r.size()];
            for (U d:r) {
                ++tested;
                auto p=qr(F(d),b);
                assert(deg(d)<7 && !p.second);
                array<int,30> w;
                if (!peel(b,d,p.first,w)) continue;
                ++successes[r.size()];
                if (++passed==1) {
                    cout<<"first b,d,e (packed decimal) "<<b<<" "<<d<<" "<<p.first<<"\nword";
                    for (int k:w) cout<<" "<<k;
                    cout<<'\n';
                }
            }
        }
        cout<<"degree "<<n<<" primes excluding s "<<primes<<" trace-zero "<<split<<endl;
    }
    cout<<"degree-seven moduli "<<all<<" admissible "<<admissible
        <<" root choices "<<tested<<" complete peelings "<<passed<<'\n';
    for (unsigned j=1;j<hist.size();++j) if (hist[j])
        cout<<"choices per modulus "<<j<<" moduli "<<hist[j]
            <<" complete peelings "<<successes[j]<<'\n';
}
"""
with tempfile.TemporaryDirectory() as td:
    exe = os.path.join(td, "search")
    compiler = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
    if not compiler:
        raise RuntimeError("No C++ compiler for the exhaustive inner loop")
    subprocess.run([compiler, "-O3", "-std=c++17", "-x", "c++", "-", "-o", exe],
                   input=src, text=True, check=True)
    run = subprocess.run([exe], capture_output=True, text=True, timeout=270)
    print(run.stdout, end="")
    if run.returncode:
        raise RuntimeError(run.stderr or f"search exited {run.returncode}")

# Independent graph replay using only the field modulus and equation (1).
def product(a, b):
    c = 0
    while b:
        if b & 1:
            c ^= a
        b >>= 1
        a <<= 1
        if a & 8:
            a ^= 0b1011
    return c

line = next((x for x in run.stdout.splitlines() if x.startswith("word ")), None)
if line:
    w = list(map(int, line.split()[1:]))
    assert len(w) == 30 and all(0 < h < 8 for h in w)
    L, R = [0]*27, [0]*27
    vertices = []
    def rhs(i, l, r):
        return product(r[0], l[i-2]) if i%4 in (2,3) else product(l[0], r[i-2])
    for j, h in enumerate(w):
        a, other = (L,R) if j%2 == 0 else (R,L)
        a[0] ^= h
        for i in range(2,27):
            a[i] = other[i] ^ rhs(i,L,R)
            if i == 2 and j%2 == 0:
                a[1] = a[2]
        vertices.append((j%2, tuple(a)))
    residuals = []
    for j, (_, a) in enumerate(vertices):
        b = vertices[(j+1)%30][1]
        l,r = (a,b) if j%2 == 0 else (b,a)
        assert l[1] == l[2] and r[1] == 0
        residuals.extend(l[i] ^ r[i] ^ rhs(i,l,r) for i in range(2,27))
    assert not any(L+R) and len(set(vertices)) == 30 and not any(residuals)
    print("replay: both endpoints zero;", len(set(vertices)),
          "distinct side-labeled vertices;", residuals.count(0), "zero cyclic residuals")
```
