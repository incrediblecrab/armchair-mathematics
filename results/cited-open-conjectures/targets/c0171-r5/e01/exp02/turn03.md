```python
from collections import Counter
from itertools import combinations
from math import isqrt
import numpy as np
import networkx as nx
import sympy as sp

Q = 10**14
W = np.array([[isqrt(Q*Q//(a*b)) if a*b else 0 for b in range(7)]
              for a in range(7)], dtype=np.int64)

def representatives(n):
    # Starting indices of equal-span chords form a circular binary word.
    full = (1 << n)-1
    seen = bytearray(1 << n)
    reps = []
    for m in range(1 << n):
        if seen[m]:
            continue
        reps.append(m)
        u, v = m, int(f"{m:0{n}b}"[::-1], 2)
        for _ in range(n):
            seen[u] = seen[v] = 1
            u = ((u << 1) & full) | (u >> (n-1))
            v = ((v << 1) & full) | (v >> (n-1))
    return np.array(reps, dtype=np.uint32)

def search(n, spans, reps):
    # Each pool permits arbitrary overlap/staggering: a vertex can send
    # spokes in both directions at each allowed cyclic span.
    full = (1 << n)-1
    best = None
    tested = 0
    def batches():
        if len(spans) == 1:
            for i in range(0,len(reps),8192):
                yield (reps[i:i+8192],)
        else:
            allm = np.arange(1 << n,dtype=np.uint32)
            for i in range(0,len(reps),4):
                first = reps[i:i+4]
                yield np.repeat(first,len(allm)), np.tile(allm,len(first))

    def rot(x,k):
        return ((x << k) & full) | (x >> (n-k))

    for layers in batches():
        B = len(layers[0])
        nz = np.bitwise_or.reduce(np.stack(layers),axis=0) != 0
        tested += int(nz.sum())
        d = np.full((n,B),2,dtype=np.int8)
        for t,mask in zip(spans,layers):
            for i in range(n):
                e = ((mask >> i) & 1).astype(np.int8)
                d[i] += e
                d[(i+t)%n] += e
        Rlo = np.zeros(B,dtype=np.int64)
        for i in range(n):
            Rlo += W[d[i],d[(i+1)%n]]
            for t,mask in zip(spans,layers):
                Rlo += W[d[i],d[(i+t)%n]] * ((mask >> i) & 1).astype(np.int64)
        rad = np.full(B,n//2,dtype=np.int16)
        for i in range(n):
            ball = np.full(B,1 << i,dtype=np.uint32)
            ecc = np.zeros(B,dtype=np.int16)
            for _ in range(n//2):
                unfinished = ball != full
                if not unfinished.any():
                    break
                ecc += unfinished
                nxt = ball | rot(ball,1) | rot(ball,n-1)
                for t,mask in zip(spans,layers):
                    nxt |= rot(ball & mask,t) | (rot(ball,n-t) & mask)
                ball = nxt
            assert np.all(ball == full)
            rad = np.minimum(rad,ecc)
        gaps = Rlo - rad.astype(np.int64)*Q
        gaps[~nz] = np.iinfo(np.int64).max
        k = int(gaps.argmin())
        if best is None or int(gaps[k]) < best[0]:
            best = int(gaps[k]), tuple(int(x[k]) for x in layers), int(rad[k])
    lo,masks,r = best
    chords = [(i,(i+t)%n) for t,m in zip(spans,masks)
              for i in range(n) if (m >> i) & 1]
    G = nx.cycle_graph(n)
    G.add_edges_from(chords)
    ecc = Counter(nx.eccentricity(G).values())
    assert min(ecc) == r
    pairs = Counter(tuple(sorted((G.degree[u],G.degree[v]))) for u,v in G.edges)
    assert sum(c*int(W[a,b]) for (a,b),c in pairs.items()) - r*Q == lo
    exact = sum(c/sp.sqrt(a*b) for (a,b),c in pairs.items())-r

    # Adding a leaf at degree d gives an increment of at least
    # 1/sqrt(d+1) - d*(1/sqrt(d)-1/sqrt(d+1)) > 1/(2*sqrt(d+1)),
    # even bounding every old neighbor's inverse square root by 1.
    # Later leaves also strictly increase R. The whole set raises radius
    # by at most one because every new leaf is adjacent to a base vertex.
    D = 2+2*len(spans)
    leaf_lo = lo + isqrt(Q*Q//(4*(D+1))) - Q
    print("C",n,"spans",spans,"nonempty labeled choices",(1 << (n*len(spans)))-1,
          "parameter cases after partial symmetry reduction",tested,
          "minimum gap bracket numerators",(lo,lo+len(G.edges)),"denominator",Q,
          "nonempty leaf extension uniform gap lower numerator",leaf_lo,
          "witness chords",chords,"ecc",sorted(ecc.items()),
          "degree pairs",sorted(pairs.items()),"exact witness gap",exact,flush=True)

for n in (12,16,20,24):
    reps = representatives(n)
    pools = combinations(range(2,6),2) if n == 12 else [(2,)]
    for spans in pools:
        search(n,spans,reps)
```
