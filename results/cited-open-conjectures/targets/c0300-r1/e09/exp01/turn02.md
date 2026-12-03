```python
import ctypes
import math
import shutil
import subprocess
import time
from collections import Counter
from pathlib import Path

import numpy as np

work = Path("/tmp/endpoint-census-rw5wsp2g")
src = r'''
#include <algorithm>
#include <cstdint>
#include <cstring>
using U = uint64_t;
struct Solver {
    int tri[56], next[128][56], n, visits, cap;
    U canonical[128]{}, dis[56]{}, overlap[56]{};
    int edge[16], pair[16], answer[16], priority[16];
    Solver() {
        int k=0;
        for(int x=0;x<256;++x) if(__builtin_popcount(x)==3) tri[k++]=x;
        for(int i=0;i<56;++i) {
            for(int j=0;j<56;++j) {
                int c=__builtin_popcount(tri[i]&tri[j]);
                if(!c) dis[i]|=U(1)<<j;
                if(c==1 || c==2) overlap[i]|=U(1)<<j;
            }
            for(int b=0;b<128;++b) {
                int x=tri[i];
                // Inside each still-interchangeable interval of colors, use a prefix.
                if(!((~x & (x>>1)) & 127 & ~b)) canonical[b]|=U(1)<<i;
                next[b][i]=b|((x^(x>>1))&127);
            }
        }
    }
    bool search(int left,int b,const U *dom) {
        if(!left) return true;
        if(++visits>cap) return false;
        int v=-1, best=100, score=-1;
        for(int r=left;r;r&=r-1) {
            int u=__builtin_ctz(r), k=__builtin_popcountll(dom[u]&canonical[b]);
            if(!k) return false;
            if(k>best) continue;
            int s=32*__builtin_popcount(edge[u]&left)+
                  2*__builtin_popcount(pair[u]&left)+priority[u];
            if(k<best || s>score) {v=u;best=k;score=s;}
        }
        left^=1<<v;
        for(U opts=dom[v]&canonical[b];opts && visits<=cap;opts&=opts-1) {
            int i=__builtin_ctzll(opts);
            U ds[16]; std::memcpy(ds,dom,n*sizeof(U));
            for(int r=edge[v]&left;r;r&=r-1) ds[__builtin_ctz(r)]&=dis[i];
            for(int r=pair[v]&left;r;r&=r-1) ds[__builtin_ctz(r)]&=overlap[i];
            answer[v]=tri[i];
            if(search(left,next[b][i],ds)) return true;
        }
        return false;
    }
    int solve(int order,const uint16_t *g,unsigned char *out,int budget) {
        n=order; cap=budget; visits=0;
        int all=(1<<n)-1, ports=0;
        U dom[16];
        for(int i=0;i<n;++i) {
            edge[i]=g[i]; if(__builtin_popcount(edge[i])<3) ports|=1<<i;
            priority[i]=0; dom[i]=(U(1)<<56)-1;
        }
        for(int i=0;i<n;++i)
            pair[i]=(ports>>i&1)? (ports & ~(edge[i]|(1<<i))) : 0;
        if(search(all,0,dom)) {
            for(int i=0;i<n;++i) out[i]=answer[i];
            return 1;
        }
        return visits>cap ? 0 : -1;
    }
};
extern "C" void batch(int n,int count,const uint16_t *graphs,
                      unsigned char *out,signed char *status,int budget) {
    static Solver s;
    for(int i=0;i<count;++i)
        status[i]=s.solve(n,graphs+i*n,out+i*n,budget);
}
'''
cpp, lib = work / "eight.cpp", work / "eight.so"
cpp.write_text(src)
cc = shutil.which("c++") or shutil.which("g++")
subprocess.run([cc, "-O3", "-std=c++14", "-shared", "-fPIC",
                str(cpp), "-o", str(lib)], check=True)
batch = ctypes.CDLL(str(lib)).batch
batch.argtypes = [ctypes.c_int, ctypes.c_int, ctypes.c_void_p, ctypes.c_void_p,
                  ctypes.c_void_p, ctypes.c_int]
batch.restype = None
t0 = time.monotonic()
pop = np.array([i.bit_count() for i in range(1 << 14)], dtype=np.uint8)
for n in (13, 14):
    graphs = np.fromfile(work / f"H{n}.bin", dtype=np.uint16).reshape(-1, n)
    counts = Counter()
    best = None
    with (work / f"eight{n}.bin").open("wb") as file:
        for i in range(0, len(graphs), 256):
            g = graphs[i:i+256]
            out = np.zeros(g.shape, dtype=np.uint8)
            status = np.zeros(len(g), dtype=np.int8)
            batch(n, len(g), g.ctypes.data, out.ctypes.data, status.ctypes.data, 750)
            ok = status == 1
            assert np.all(pop[out[ok]] == 3)
            deg = pop[g]
            edges = deg.sum(axis=1) // 2
            n_pairs = np.zeros(len(g), dtype=int)
            for u in range(n):
                for v in range(u):
                    adj = ((g[:, u] >> v) & 1).astype(bool)
                    joint = pop[out[:, u] & out[:, v]]
                    portpair = (deg[:, u] < 3) & (deg[:, v] < 3) & ~adj
                    assert not np.any(ok & adj & (joint != 0))
                    assert not np.any(ok & portpair & ((joint < 1) | (joint > 2)))
                    n_pairs += portpair
            counts.update(zip(edges.tolist(), status.tolist()))
            out.tofile(file)
            for j in np.flatnonzero(ok & (edges >= n + 4)):
                key = (int(n_pairs[j]), int(edges[j]))
                if best is None or key > best[0]:
                    best = (key, g[j].tolist(), out[j].tolist())
    print("order", n, "by m: (exact eight-row laws, search budget reached,"
          " exhaustive eight-row misses)", flush=True)
    for m in sorted(set(k[0] for k in counts)):
        print(m, tuple(counts[m, s] for s in (1, 0, -1)))
    print("Total exact:", sum(v for (m, s), v in counts.items() if s == 1),
          "/", len(graphs), "example ((pairs, edges), adjacency masks,"
          " per-vertex color masks):", best, "elapsed", round(time.monotonic()-t0, 2),
          flush=True)
```
