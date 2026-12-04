```python
import ctypes as ct
import math
import shutil
import subprocess
import time
from pathlib import Path

import numpy as np

work = Path("/tmp/translate35-izjuxyoh")
data = np.load(work / "survivors.npz", allow_pickle=False)
B = data["B"]
K = data["k"]
assert len(B) == 15017 and np.all(B[1:] > B[:-1])

src = r"""
#include <algorithm>
#include <cstdint>
#include <vector>

using U = uint32_t;
using L = uint64_t;

struct RNG {
    L state;
    U get() {
        state ^= state >> 12;
        state ^= state << 25;
        state ^= state >> 27;
        return U((state * 2685821657736338717ULL) >> 32);
    }
};
static int insert(U *p, U v) {
    while (v) {
        int i = __builtin_ctz(v);
        if (!p[i]) { p[i] = v; return i; }
        v ^= p[i];
    }
    return -1;
}

struct Action {
    int q, f, a, b, e;
    U fix, lower, topA, topB, maskA, maskB;
    Action(int Q, int F, int A, int B):
        q(Q), f(F), a(A), b(B), e(Q == 5 ? 4 : 3),
        fix((1u << F)-1), lower(0), topA(0), topB(0), maskA(0), maskB(0) {
        for (int j=0; j<a+b; ++j) {
            int i=f+e*j;
            U top=1u << (i+e-1), block=((1u << e)-1) << i;
            lower |= block ^ top;
            if (j<a) { topA |= top; maskA |= block; }
            else     { topB |= top; maskB |= block; }
        }
    }
    U step(U v) const {
        U ca=(v & topA) >> (e-1), cb=(v & topB) >> (e-1);
        return (v & fix) ^ ((v & lower) << 1) ^ (ca*(q==5 ? 15u : 3u)) ^ (cb*5u);
    }
};

// A B translate at CRT shift (s,0) uses fibre x with exponent set Y[x-s].
// Projecting onto any selection of isotypic components gives a necessary
// span bound. Within a fibre one nonzero entry per active type already
// realizes the largest possible local rank.
static bool viable(const Action &T, const U *Y, int g) {
    int types=(T.f ? 1:0) | (T.a ? 2:0) | (T.b ? 4:0);
    U v=(T.f ? 1u:0u) | (T.a ? (1u << T.f):0u)
        | (T.b ? (1u << (T.f+T.e*T.a)):0u), V[7];
    for (int j=0; j<T.q; ++j) { V[j]=v; v=T.step(v); }
    if (v!=V[0]) return false;
    for (int sel=types; sel; sel=(sel-1)&types) {
        U mask=((sel&1)?T.fix:0) | ((sel&2)?T.maskA:0) | ((sel&4)?T.maskB:0);
        int target=__builtin_popcount(mask), upper=0;
        for (int x=0; x<g; ++x) {
            U piv[18]={};
            for (U m=Y[x]; m; m &= m-1)
                upper += insert(piv,V[__builtin_ctz(m)] & mask)>=0;
        }
        if (upper < target) return false;
    }
    return true;
}

extern "C" int search(L B, int q, int rounds, L seed, U *out, int *info) {
    int g=35/q, k=__builtin_popcountll(B), e=(q==5 ? 4:3);
    U Y[7]={}, limit=1u << k;
    for (int i=0; i<35; ++i) if ((B >> i)&1)
        Y[i%g] |= 1u << (i%q);

    std::vector<Action> acts;
    for (int f=k%e; f<=std::min(g,k); f+=e) {
        int blocks=(k-f)/e;
        for (int b=0; b<=(q==7 ? blocks:0); ++b) {
            Action T(q,f,blocks-b,b);
            if (viable(T,Y,g)) acts.push_back(T);
        }
    }
    if (acts.empty()) return 0;
    RNG rng{seed ? seed : 1};
    for (int i=int(acts.size())-1; i>0; --i)
        std::swap(acts[i],acts[rng.get()%(i+1)]);
    for (int r=0; r<rounds; ++r) for (const Action &T: acts) {
        U bases[7][18]={}, chosen[7][7]={};
        int order[7]={0,1,2,3,4,5,6};
        for (int j=g-1; j>0; --j) std::swap(order[j],order[rng.get()%(j+1)]);
        bool complete=true;
        for (int depth=0; depth<g; ++depth) {
            int x=order[depth];
            U v=rng.get() & (limit-1), stride=rng.get() | 1u;
            U cap=std::min(limit, U(depth+1==g ? 64 : 24));
            bool ok=false;
            for (U attempt=0; attempt<cap; ++attempt, v=(v+stride)&(limit-1)) {
                if (!v) continue;
                U orb[7], w=v;
                for (int j=0; j<q; ++j) { orb[j]=w; w=T.step(w); }
                U *undo[18]; int used=0;
                bool independent=true;
                for (int s=0; s<g && independent; ++s) {
                    for (U m=Y[(x-s+g)%g]; m; m &= m-1) {
                        int h=insert(bases[s],orb[__builtin_ctz(m)]);
                        if (h<0) { independent=false; break; }
                        undo[used++]=&bases[s][h];
                    }
                }
                if (independent) {
                    std::copy(orb,orb+q,chosen[x]);
                    ok=true;
                    break;
                }
                while (used) *undo[--used]=0;
            }
            if (!ok) { complete=false; break; }
        }
        if (complete) {
            for (int i=0; i<35; ++i) out[i]=chosen[i%g][i%q];
            info[0]=T.f; info[1]=T.a; info[2]=T.b;
            return 1;
        }
    }
    return 0;
}
"""
compiler = next((p for name in ("c++", "g++", "clang++")
                 if (p := shutil.which(name))), None)
if compiler is None:
    print("C++ compiler unavailable; enumeration is saved, no basis claims.")
else:
    cpp, lib = work / "equivariant.cpp", work / "equivariant.so"
    cpp.write_text(src)
    subprocess.run([compiler, "-O3", "-std=c++11", "-shared", "-fPIC",
                    str(cpp), "-o", str(lib)], check=True)
    search = ct.CDLL(str(lib)).search
    u32ptr = ct.POINTER(ct.c_uint32)
    intptr = ct.POINTER(ct.c_int)
    search.argtypes = [ct.c_uint64, ct.c_int, ct.c_int, ct.c_uint64,
                       u32ptr, intptr]
    search.restype = ct.c_int
    cols = np.zeros((len(B), 35), dtype=np.uint32)
    kind = np.zeros(len(B), dtype=np.uint8)
    info = np.zeros((len(B), 3), dtype=np.int32)
    tried = np.zeros(len(B), dtype=bool)
    start = time.monotonic()
    for i, b in enumerate(map(int, B)):
        if time.monotonic()-start > 210:
            break
        for q in (7, 5):
            seed = ((b+1)*0x9e3779b97f4a7c15 + q) % (1 << 64)
            if search(b, q, 4, seed, cols[i].ctypes.data_as(u32ptr),
                      info[i].ctypes.data_as(intptr)):
                kind[i] = q
                break
        tried[i] = True

    # Independent verifier: actual cyclic shifts, highest-bit pivots, no CRT
    # reduction, no use of the search's intermediate elimination state.
    checked = 0
    for i in np.flatnonzero(kind):
        b, k, v = int(B[i]), int(K[i]), cols[i].tolist()
        supp = [j for j in range(35) if b >> j & 1]
        assert len(supp) == k and all(0 <= c < (1 << k) for c in v)
        for t in range(35):
            piv = [0]*k
            for j in supp:
                c = v[(j+t) % 35]
                while c and piv[c.bit_length()-1]:
                    c ^= piv[c.bit_length()-1]
                assert c, (b, t, j)
                piv[c.bit_length()-1] = c
            checked += 1
    dest = work / "bases-first.npz"
    np.savez_compressed(dest, B=B, cols=cols, kind=kind, info=info, tried=tried)
    print("k : tried, order-7, order-5, tried without certificate, not tried")
    for k in range(1, 18):
        m = K == k
        print(k, *(int(np.sum(m & z)) for z in
                   (tried, kind == 7, kind == 5, tried & (kind == 0), ~tried)))
    residual = np.flatnonzero(kind == 0)
    print("verified classes", int(np.count_nonzero(kind)), "translate ranks", checked,
          "residual", len(residual), "seconds", round(time.monotonic()-start, 1))
    print("first residual masks", B[residual[:20]].tolist())
    print("saved", dest)
```
