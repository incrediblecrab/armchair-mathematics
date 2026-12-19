```python
import ctypes
import itertools
import math
import shutil
import struct
import subprocess
import tempfile
import time
from collections import Counter, defaultdict
from fractions import Fraction
from pathlib import Path

import networkx as nx
import numpy as np
from scipy.optimize import linprog

start = time.monotonic()
work = Path(tempfile.mkdtemp(prefix="endpoint-census-"))
geng = shutil.which("nauty-geng") or shutil.which("geng")
cc = shutil.which("c++") or shutil.which("g++") or shutil.which("clang++")
print("Private census directory:", work, "geng:", geng, "compiler:", cc, flush=True)

# When geng is unavailable, grow each order from all its subcubic trees.
# Canonicalize every one-edge augmentation by equitable refinement followed
# by exhaustive individualization. Only interchangeable twins are skipped.
native = None
if not geng and cc:
    src = r'''
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstring>
using A = std::array<uint16_t,16>;
using C = std::array<int,16>;
static void canon(int n,const A &a,C c,int k,A &best) {
    for (;;) {
        C s{};
        for(int i=0;i<n;++i) {
            int b[3]={}, h=0;
            for(unsigned x=a[i];x;x&=x-1) b[h++]=c[__builtin_ctz(x)];
            std::sort(b,b+3);
            s[i]=((((c[i]*16+b[0])*16+b[1])*16+b[2])*16+i);
        }
        std::sort(s.begin(),s.begin()+n);
        int q=0,last=-1;
        for(int j=0;j<n;++j) {
            int t=s[j]/16;
            if(t!=last) {++q;last=t;}
            c[s[j]%16]=q;
        }
        if(q==k) break;
        k=q;
    }
    if(k==n) {
        A b{};
        for(int i=0;i<n;++i)
            for(unsigned x=a[i];x;x&=x-1)
                b[c[i]-1]|=1u<<(c[__builtin_ctz(x)]-1);
        if(b<best) best=b;
        return;
    }
    C sizes{};
    for(int i=0;i<n;++i) ++sizes[c[i]];
    int t=0;
    for(int j=1;j<=k;++j)
        if(sizes[j]>1 && (!t || sizes[j]<sizes[t])) t=j;
    for(int i=0;i<n;++i) if(c[i]==t) {
        bool twin=false;
        for(int j=0;j<i;++j) if(c[j]==t &&
            !((a[i]^a[j]) & ~((1u<<i)|(1u<<j)))) {twin=true;break;}
        if(!twin) {C d=c; d[i]=k+1; canon(n,a,d,k+1,best);}
    }
}
extern "C" int children(int n,const char *in,char *out) {
    A a{}; std::memcpy(a.data(),in,n*2);
    int h=0;
    for(int i=0;i<n;++i) if(__builtin_popcount(a[i])<3)
        for(int j=0;j<i;++j) if(__builtin_popcount(a[j])<3 &&
            !(a[i]&(1u<<j)) && !(a[i]&a[j])) {
            a[i]^=1u<<j; a[j]^=1u<<i;
            A best;best.fill(65535); C c;c.fill(1);
            canon(n,a,c,1,best);
            std::memcpy(out+h*n*2,best.data(),n*2); ++h;
            a[i]^=1u<<j; a[j]^=1u<<i;
        }
    return h;
}'''
    cpp, lib = work / "canonical.cpp", work / "canonical.so"
    cpp.write_text(src)
    subprocess.run([cc, "-O3", "-std=c++14", "-shared", "-fPIC",
                    str(cpp), "-o", str(lib)], check=True)
    native = ctypes.CDLL(str(lib)).children
    native.argtypes = [ctypes.c_int, ctypes.c_char_p, ctypes.c_void_p]
    native.restype = ctypes.c_int

def pack_graph(G, fmt):
    return fmt.pack(*(sum(1 << v for v in G[u]) for u in range(len(G))))

def planar(raw, fmt, n, m):
    # A connected nonplanar graph has cycle rank at least four.
    if m <= n + 2:
        return True
    G = nx.Graph()
    G.add_nodes_from(range(n))
    for u, row in enumerate(fmt.unpack(raw)):
        x = row & ((1 << u) - 1)
        while x:
            b = x & -x
            G.add_edge(u, b.bit_length() - 1)
            x ^= b
    return nx.check_planarity(G)[0]

def layers(n, fmt):
    if geng:
        grouped = defaultdict(list)
        with subprocess.Popen([geng, "-q", "-c", "-t", "-D3", str(n)],
                              stdout=subprocess.PIPE) as proc:
            for line in proc.stdout:
                G = nx.from_graph6_bytes(line.strip())
                m = G.number_of_edges()
                raw = pack_graph(G, fmt)
                if planar(raw, fmt, n, m):
                    grouped[m].append(raw)
            if proc.wait() != 0:
                raise RuntimeError("geng failed")
        yield from sorted(grouped.items())
        return
    curr = {pack_graph(T, fmt) for T in nx.nonisomorphic_trees(n)
            if max(dict(T.degree()).values()) <= 3}
    m = n - 1
    buf = ctypes.create_string_buffer(2 * n * math.comb(n, 2))
    while curr:
        yield m, sorted(curr)
        if not native:
            return
        cand = set()
        for raw in curr:
            k = native(n, raw, buf)
            chunk = buf.raw[:k * fmt.size]
            cand.update(chunk[i:i + fmt.size] for i in range(0, len(chunk), fmt.size))
        m += 1
        curr = {raw for raw in cand if planar(raw, fmt, n, m)}

def exact_trial(adj):
    n = len(adj)
    masks = [0]
    for v, neighbors in enumerate(adj):
        masks += [s | (1 << v) for s in masks if not (s & neighbors)]
    S = np.array(masks, dtype=np.int64)
    V = ((S[None, :] >> np.arange(n)[:, None]) & 1).astype(np.int8)
    ports = [v for v in range(n) if adj[v].bit_count() < 3]
    pairs = [(u, v) for u, v in itertools.combinations(ports, 2)
             if not (adj[u] >> v) & 1]
    J = np.array([V[u] * V[v] for u, v in pairs], dtype=np.int8).reshape(len(pairs), len(S))
    E = np.vstack((np.ones(len(S), dtype=np.int8), V))
    # LP masses are in eighths: total 8, vertex sums 3, pair sums in [1,2].
    r = linprog(np.zeros(len(S)), A_eq=E, b_eq=[8] + [3] * n,
                A_ub=np.vstack((-J, J)) if pairs else None,
                b_ub=[-1] * len(pairs) + [2] * len(pairs) if pairs else None,
                method="highs-ds")
    if not r.success:
        return "LP flag " + str(r.status), None
    ix = np.flatnonzero(r.x > 1e-10)
    f = [Fraction(float(r.x[i])).limit_denominator(10**6) for i in ix]
    D = math.lcm(*(x.denominator for x in f))
    w = np.array([x.numerator * (D // x.denominator) for x in f], dtype=object)
    if (sum(w) != 8 * D or any(z <= 0 for z in w)
            or any(t != 3 * D for t in V[:, ix] @ w)
            or any(not D <= t <= 2 * D for t in J[:, ix] @ w)):
        return "needs exact basis reconstruction", None
    assert all(not (adj[v] & masks[i]) for i in ix for v in range(n) if masks[i] >> v & 1)
    return "exact", (len(pairs), 8 * D, [(masks[i], int(z)) for i, z in zip(ix, w)])

orders = (12, 13, 14) if geng or native else (13, 14)
for n in orders:
    fmt = struct.Struct("=" + "H" * n)
    counts, trials, example = {}, Counter(), None
    with (work / f"H{n}.bin").open("wb") as file:
        for m, level in layers(n, fmt):
            counts[m] = len(level)
            file.write(b"".join(level))
            if n >= 13:
                # A reproducible first batch spanning every edge count.
                for raw in (level[j] for j in sorted({0, len(level)//3, 2*len(level)//3})):
                    adj = fmt.unpack(raw)
                    status, cert = exact_trial(adj)
                    trials[status] += 1
                    if status != "exact":
                        print("Follow up:", n, m, adj, status, flush=True)
                    elif cert[0] >= 3 and (example is None or
                            (cert[1], len(cert[2])) < (example[1], len(example[2]))):
                        example = (*cert, adj)
    print("order", n, "complete census" if geng or native else "trees only",
          "by edge count", counts, "total", sum(counts.values()),
          "initial simultaneous LP tests", dict(trials), flush=True)
    if n == 12:
        assert sum(counts.values()) == 6379
    if example:
        print("Exact example (number of pairs, probability denominator,"
              " (independent mask,numerator) list, adjacency masks):", example, flush=True)
print("Record layout: n native-endian uint16 adjacency masks, vertices in bit order."
      " Elapsed seconds:", round(time.monotonic() - start, 2), flush=True)
```
