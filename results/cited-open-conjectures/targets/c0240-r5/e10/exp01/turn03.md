```python
import base64
import ctypes as C
import hashlib
import math
import shutil
import subprocess
import tempfile
import time
import zlib
from pathlib import Path

import numpy as np

start = time.monotonic()
N, F, S = 35, (1 << 35) - 1, 1 << 17
units = [a for a in range(1, N) if math.gcd(a, N) == 1]
if hasattr(np, "bitwise_count"):
    pc = np.bitwise_count
else:
    lut = np.array([i.bit_count() for i in range(4096)], dtype=np.uint8)
    def pc(x):
        return lut[x & 4095] + lut[(x >> 12) & 4095] + lut[x >> 24]

def rot(x, j):
    return ((x << j) & F) | (x >> (35-j))

def minrot(x):
    y = x.copy()
    for j in range(1, 35):
        np.minimum(y, rot(x, j), out=y)
    return y

def necklaces(w):
    top = 35 - (35+w-1)//w
    lo = top//2
    a = np.arange(1 << lo, dtype=np.uint64)
    b = np.arange(1 << (top-lo), dtype=np.uint64)
    ca, cb = pc(a), pc(b)
    for i in range(w):
        A = (a[ca == i] << 1) | 1
        D = b[cb == w-1-i] << (lo+1)
        if not len(A) or not len(D):
            continue
        step = max(1, 32768//len(A))
        for j in range(0, len(D), step):
            e = (A[None, :] | D[j:j+step, None]).ravel()
            for s in range(1, 35):
                e = e[e <= rot(e, s)]
                if not len(e):
                    break
            if len(e):
                yield e

weight = np.array([0] + [S >> d for d in range(1, 18)], dtype=np.int32)
shifts = (1, 5, 7)
toggle = {}
for t in shifts:
    c = [sum(1 << j for j in range(i, 35, t)) for i in range(t)]
    toggle[t] = np.array([sum(v for i, v in enumerate(c) if m >> i & 1)
                          for m in range(1 << t)], dtype=np.uint64)

hits = []
raw = np.zeros((3, 5), dtype=np.int64)
for d in range(1, 6):
    for e in necklaces(2*d):
        p = np.where(rot(e, 5) == e, 5, np.where(rot(e, 7) == e, 7, 35))
        for ti, t in enumerate(shifts):
            x = e.copy()
            j = t
            while j < 35:
                x ^= (x << j) & F
                j *= 2
            good = (x >> (35-t)) == 0
            raw[ti, d-1] += int(p[good].sum()) * (1 << t)
            if not np.any(good):
                continue
            b = (x[good, None] ^ toggle[t][None, :]).ravel()
            b = b[pc(b) <= 17]
            half = np.zeros(len(b), dtype=np.int32)
            stab = np.ones(len(b), dtype=np.int32)
            for s in range(1, 18):
                delta = pc(rot(b, s) & ~b)
                half += weight[delta]
                stab += 2*(delta == 0)
            b = b[3*half > S*stab]
            if len(b):
                hits.append(minrot(b))
for ti, t in enumerate(shifts):
    c = [1] + [0]*10
    for _ in range(t):
        c = [sum(2*math.comb(35//t, h)*c[j-h]
                 for h in range(0, min(35//t, j)+1, 2)) for j in range(11)]
    assert raw[ti].tolist() == c[2::2]

seeds = np.unique(np.concatenate(hits))
del hits
assert len(seeds) == 261093
tabs = {a: np.array([[sum(1 << ((a*(7*j+i)) % 35) for i in range(7) if m >> i & 1)
                      for m in range(128)] for j in range(5)], dtype=np.uint64)
        for a in units}
blocks = []
for j in range(0, len(seeds), 8192):
    x = seeds[j:j+8192]
    best = x.copy()
    for a in units[1:]:
        tab = tabs[a]
        y = tab[0, x & 127]
        for z in range(1, 5):
            y |= tab[z, (x >> (7*z)) & 127]
        np.minimum(best, minrot(y), out=best)
    blocks.append(np.unique(best))
B = np.unique(np.concatenate(blocks))
K = pc(B)
assert np.bincount(K, minlength=18).tolist() == [
    0,1,3,12,76,408,1998,8092,1651,559,311,295,244,267,276,270,278,276]
period = np.where(rot(B, 5) == B, 5, np.where(rot(B, 7) == B, 7, 35))
hn = np.zeros(len(B), dtype=np.int32)
for t in range(1, 35):
    hn += (t < period)*weight[pc(rot(B, t) & ~B)]
assert np.all(3*hn > 2*S)
print("Rebuilt and audited", len(B), "survivors; SHA256 of sorted little-endian uint64 masks:",
      hashlib.sha256(B.astype("<u8").tobytes()).hexdigest(), flush=True)

src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>
using U=uint32_t;
using L=uint64_t;
struct RNG {
    L x;
    U get() {
        x ^= x>>12; x ^= x<<25; x ^= x>>27;
        return U((x*2685821657736338717ULL)>>32);
    }
    void shuffle(int *a,int n) {
        for(int i=n-1;i>0;--i) std::swap(a[i],a[get()%(i+1)]);
    }
};
static int ins(U *p,U x) {
    while(x) {
        int j=__builtin_ctz(x);
        if(!p[j]) { p[j]=x; return j; }
        x^=p[j];
    }
    return -1;
}
struct Act {
    int q,f,a,b,e;
    U fix,lower=0,ta=0,tb=0,ma=0,mb=0;
    Act(int Q,int F,int A,int B):q(Q),f(F),a(A),b(B),e(Q==5?4:3),fix((1u<<F)-1) {
        for(int j=0;j<a+b;++j) {
            U m=((1u<<e)-1)<<(f+e*j), h=1u<<(f+e*j+e-1);
            lower|=m^h;
            if(j<a) { ta|=h; ma|=m; } else { tb|=h; mb|=m; }
        }
    }
    U step(U v) const {
        return (v&fix)^((v&lower)<<1)^(((v&ta)>>(e-1))*(q==5?15u:3u))
               ^(((v&tb)>>(e-1))*5u);
    }
    bool viable(const U *Y,int g) const {
        int types=(f?1:0)|(a?2:0)|(b?4:0);
        U v=(f?1u:0)|(a?(1u<<f):0)|(b?(1u<<(f+e*a)):0), V[7];
        for(int j=0;j<q;++j) { V[j]=v; v=step(v); }
        if(v!=V[0]) return false;
        for(int s=types;s;s=(s-1)&types) {
            U m=((s&1)?fix:0)|((s&2)?ma:0)|((s&4)?mb:0);
            int upper=0;
            for(int x=0;x<g;++x) {
                U p[18]={};
                for(U y=Y[x];y;y&=y-1) upper+=ins(p,V[__builtin_ctz(y)]&m)>=0;
            }
            if(upper<__builtin_popcount(m)) return false;
        }
        return true;
    }
};
extern "C" int eqsearch(L B,int q,int rounds,L seed,U *out) {
    RNG rng{seed?seed:1};
    int g=35/q,k=__builtin_popcountll(B),e=q==5?4:3;
    U Y[7]={}, lim=1u<<k;
    for(int j=0;j<35;++j) if((B>>j)&1) Y[j%g]|=1u<<(j%q);
    std::vector<Act> acts;
    for(int f=k%e;f<=std::min(g,k);f+=e) {
        int blocks=(k-f)/e;
        for(int b=0;b<=(q==7?blocks:0);++b) {
            Act T(q,f,blocks-b,b);
            if(T.viable(Y,g)) acts.push_back(T);
        }
    }
    if(acts.empty()) return 0;
    for(int i=int(acts.size())-1;i>0;--i) std::swap(acts[i],acts[rng.get()%(i+1)]);
    for(int r=0;r<rounds;++r) for(const Act &T:acts) {
        U piv[7][18]={}, chosen[7][7]={};
        int order[7]={0,1,2,3,4,5,6};
        rng.shuffle(order,g);
        bool done=true;
        for(int dep=0;dep<g;++dep) {
            int x=order[dep];
            U v=rng.get()&(lim-1), stride=rng.get()|1u;
            bool ok=false;
            for(U j=0;j<std::min(lim,U(dep+1==g?96:32));++j,v=(v+stride)&(lim-1)) {
                if(!v) continue;
                U orb[7],w=v,*undo[18]; int used=0;
                for(int h=0;h<q;++h) { orb[h]=w; w=T.step(w); }
                bool free=true;
                for(int s=0;s<g && free;++s) for(U m=Y[(x-s+g)%g];m;m&=m-1) {
                    int h=ins(piv[s],orb[__builtin_ctz(m)]);
                    if(h<0) { free=false; break; }
                    undo[used++]=&piv[s][h];
                }
                if(free) { std::copy(orb,orb+q,chosen[x]); ok=true; break; }
                while(used) *undo[--used]=0;
            }
            if(!ok) { done=false; break; }
        }
        if(done) {
            for(int j=0;j<35;++j) out[j]=chosen[j%g][j%q];
            return 1;
        }
    }
    return 0;
}

// No equivariance. At a coordinate belonging to a nearly completed
// translate, independence imposes one affine equation on its new column.
extern "C" int unrestricted(L B,int rounds,L seed,U *out) {
    RNG rng{seed?seed:1};
    int k=__builtin_popcountll(B),edges[35][18]={};
    U lim=1u<<k,mask=lim-1;
    for(int x=0;x<35;++x) {
        int n=0;
        for(int j=0;j<35;++j) if((B>>j)&1) edges[x][n++]=(x-j+35)%35;
    }
    for(int r=0;r<rounds;++r) {
        int ord[35],count[35]={}; U piv[35][18]={};
        for(int i=0;i<35;++i) ord[i]=i;
        rng.shuffle(ord,35);
        bool complete=true;
        for(int dep=0;dep<35;++dep) {
            int x=ord[dep]; U eq[18]={}; bool consistent=true;
            for(int jj=0;jj<k && consistent;++jj) {
                int s=edges[x][jj];
                if(count[s]!=k-1) continue;
                U n=0;
                for(int h=k-1;h>=0;--h)
                    if(!piv[s][h] || __builtin_parity(piv[s][h]&n)) n|=1u<<h;
                U row=n|lim;
                while(row&mask) {
                    int h=__builtin_ctz(row&mask);
                    if(!eq[h]) { eq[h]=row; row=0; break; }
                    row^=eq[h];
                }
                if(row) consistent=false;
            }
            if(!consistent) { complete=false; break; }
            U u=rng.get()&mask,stride=rng.get()|1u;
            bool ok=false;
            for(U tr=0;tr<std::min(lim,128u);++tr,u=(u+stride)&mask) {
                U v=u;
                for(int h=k-1;h>=0;--h)
                    if(eq[h] && __builtin_parity(eq[h]&v)!=int(eq[h]>>k)) v^=1u<<h;
                if(!v) continue;
                U *undo[18]; int used=0;
                for(int jj=0;jj<k;++jj) {
                    int s=edges[x][jj], h=ins(piv[s],v);
                    if(h<0) break;
                    undo[used++]=&piv[s][h];
                }
                if(used==k) {
                    out[x]=v;
                    for(int jj=0;jj<k;++jj) ++count[edges[x][jj]];
                    ok=true; break;
                }
                while(used) *undo[--used]=0;
            }
            if(!ok) { complete=false; break; }
        }
        if(complete) return 1;
    }
    return 0;
}
"""
compiler = next(p for s in ("c++", "g++", "clang++") if (p := shutil.which(s)))
cols = np.zeros((len(B), 35), dtype=np.uint32)
kind = np.zeros(len(B), dtype=np.uint8)
P = C.POINTER(C.c_uint32)
def seed(b, tag):
    return ((b+1)*0x9e3779b97f4a7c15 + tag) & ((1 << 64)-1)

with tempfile.TemporaryDirectory(prefix="basis35-") as tmp:
    path = Path(tmp)
    (path/"b.cpp").write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++11", "-shared", "-fPIC",
                    str(path/"b.cpp"), "-o", str(path/"b.so")], check=True)
    lib = C.CDLL(str(path/"b.so"))
    eq, un = lib.eqsearch, lib.unrestricted
    eq.argtypes = [C.c_uint64, C.c_int, C.c_int, C.c_uint64, P]
    un.argtypes = [C.c_uint64, C.c_int, C.c_uint64, P]
    eq.restype = un.restype = C.c_int
    for i, b in enumerate(map(int, B)):
        ptr = cols[i].ctypes.data_as(P)
        for q in (7, 5):
            if eq(b, q, 8, seed(b, q), ptr):
                kind[i] = q
                break
    print("order 7:", int((kind == 7).sum()), "order 5:", int((kind == 5).sum()),
          "remaining:", int((kind == 0).sum()), "seconds:", round(time.monotonic()-start, 1),
          flush=True)
    for budget in (16, 128, 1024, 8192):
        rem = np.flatnonzero(kind == 0)
        if not len(rem):
            break
        for i in rem:
            if time.monotonic()-start > 210:
                break
            b = int(B[i])
            if un(b, budget, seed(b, 100+budget), cols[i].ctypes.data_as(P)):
                kind[i] = 1
        print("unrestricted restart budget", budget, "remaining", int((kind == 0).sum()),
              flush=True)
        if time.monotonic()-start > 210:
            break

def verify(supp, v):
    k = len(supp)
    assert len(v) == 35 and all(0 <= x < (1 << k) for x in v)
    for t in range(35):
        p = [0]*k
        for j in supp:
            x = v[(j+t) % 35]
            while x and p[x.bit_length()-1]:
                x ^= p[x.bit_length()-1]
            assert x, (supp, v, t, j)
            p[x.bit_length()-1] = x

def dual(supp, outside, v):
    # Express the outside columns in the basis on B. Transpose the
    # resulting block and adjoin an identity on the outside coordinates.
    k = len(supp)
    pivot, coeff = [0]*k, [0]*k
    for i, j in enumerate(supp):
        x, y = v[j], 1 << i
        while x:
            h = x.bit_length()-1
            if not pivot[h]:
                pivot[h], coeff[h] = x, y
                break
            x, y = x ^ pivot[h], y ^ coeff[h]
        assert x
    w = [0]*35
    for i, j in enumerate(outside):
        x, y = v[j], 0
        while x:
            h = x.bit_length()-1
            x, y = x ^ pivot[h], y ^ coeff[h]
        w[j] = 1 << i
        while y:
            low = y & -y
            w[supp[low.bit_length()-1]] |= 1 << i
            y ^= low
    return w

ncert = 0
for i in np.flatnonzero(kind):
    b = int(B[i])
    supp = [j for j in range(35) if b >> j & 1]
    outside = [j for j in range(35) if not (b >> j & 1)]
    v = cols[i].tolist()
    verify(supp, v)
    verify(outside, dual(supp, outside, v))
    ncert += 1
print("k : order7, order5, unrestricted, unresolved")
for k in range(1, 18):
    print(k, *(int(((K == k) & (kind == q)).sum()) for q in (7, 5, 1, 0)))
print("verified:", ncert, "primal ranks:", 35*ncert, "dual ranks:", 35*ncert)
print("SHA256 of verified rows in mask order (uint64 mask then 35 uint32 columns, little endian):",
      hashlib.sha256(b"".join(int(B[i]).to_bytes(8, "little") + cols[i].astype("<u4").tobytes()
                              for i in np.flatnonzero(kind))).hexdigest())
ix = np.flatnonzero(kind == 1)
if not len(ix):
    ix = np.flatnonzero(kind)
if len(ix):
    i = max(ix, key=lambda a: (int(K[a]), int(hn[a]), int(B[a])))
    g = math.gcd(int(hn[i]), S)
    print("example upper certificate: mask", int(B[i]), "size", int(K[i]),
          "H", f"{int(hn[i])//g}/{S//g}", "kind", int(kind[i]), "cols", cols[i].tolist())
rem = B[kind == 0]
if len(rem) <= 256:
    print("all unresolved masks:", rem.tolist())
else:
    print("all unresolved masks, base85(zlib(little-endian uint64)):",
          base64.b85encode(zlib.compress(rem.astype("<u8").tobytes())).decode())
print("elapsed seconds", round(time.monotonic()-start, 1))
```
