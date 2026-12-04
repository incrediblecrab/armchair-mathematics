```python
from itertools import product
from collections import Counter
from math import isqrt, prod
import numpy as np

# Antipodal prefix labels from a standard chain and a chain with one
# adjacent transposition. Duplicate one nontop label. Optimize over ALL
# upward parent choices, all additional allowed edges, and all degrees.
S = 1 << 40

def signature(hist):
    # Coefficient of sqrt(q) is count/(b*q) when degree product is b*b*q.
    from fractions import Fraction
    out = {}
    for p, count in hist.items():
        b = max(k for k in range(1, isqrt(p) + 1) if p % (k*k) == 0)
        q = p // (b*b)
        out[q] = out.get(q, 0) + Fraction(count, b*q)
    return tuple(sorted(out.items()))

def compare(a, b):
    if signature(a) == signature(b):
        return 0
    scale = S
    while True:
        la, lb = (sum(c * isqrt(scale*scale // p) for p,c in h.items())
                  for h in (a,b))
        if la + sum(a.values()) <= lb:
            return -1
        if lb + sum(b.values()) <= la:
            return 1
        scale <<= 32

def solve(d):
    top = (1 << d) - 1
    base = {(1 << k)-1 for k in range(d+1)}
    base |= {top ^ x for x in base}
    seen = set()
    best = [None, None]
    counts = [0, 0]
    profiles = 0
    for j in range(d-1):
        x = ((1 << j)-1) | (1 << (j+1))
        labels = tuple(sorted(base | {x, top ^ x}))
        if labels in seen:
            continue
        seen.add(labels)
        for copied in labels:
            if copied == top:
                continue
            V = labels + (copied,)
            n = len(V)
            blocks, edges = [], []
            for u, x in enumerate(V):
                if x == top:
                    continue
                start = len(edges)
                edges.extend((u,v) for v,y in enumerate(V)
                             if (x & y) == x and (x ^ y).bit_count() == 1)
                k = len(edges)-start
                assert k
                blocks.append((start, k, 1))  # nonempty upward edge set
            blocks.append((len(edges), 1, 0))  # optional same-label edge
            edges.append((labels.index(copied), n-1))
            profiles += 1
            total = prod((1 << k)-first for _,k,first in blocks)
            m = len(edges)
            lo_weight = np.array([0] + [isqrt(S*S // p)
                                  for p in range(1, n*n+1)], dtype=np.int64)
            for offset in range(0, total, 2048):
                idx = np.arange(offset, min(offset+2048,total), dtype=np.int64)
                h = len(idx)
                mask = np.empty((m,h), dtype=np.bool_)
                for start,k,first in blocks:
                    radix = (1 << k)-first
                    z = idx % radix + first
                    idx //= radix
                    for bit in range(k):
                        mask[start+bit] = (z >> bit) & 1
                deg = np.zeros((n,h), dtype=np.int16)
                for i,(u,v) in enumerate(edges):
                    deg[u] += mask[i]
                    deg[v] += mask[i]
                lo = np.zeros(h, dtype=np.int64)
                for i,(u,v) in enumerate(edges):
                    lo += mask[i] * lo_weight[deg[u]*deg[v]]
                rank = mask.sum(axis=0) - n + 1
                for cat,valid in enumerate((np.ones(h,dtype=bool), rank >= 5)):
                    counts[cat] += int(valid.sum())
                    if not valid.any():
                        continue
                    floor_min = int(lo[valid].min())
                    if best[cat] and floor_min > best[cat][0]:
                        continue
                    # Every true cost lies in [lo/S,(lo+m)/S].
                    # Inspect every candidate whose interval can win.
                    threshold = min(floor_min+m, best[cat][0] if best[cat] else floor_min+m)
                    checked = set()
                    for t in np.flatnonzero(valid & (lo <= threshold)):
                        used = [edges[i] for i in np.flatnonzero(mask[:,t])]
                        hist = Counter(int(deg[u,t])*int(deg[v,t]) for u,v in used)
                        key = tuple(sorted(hist.items()))
                        if key in checked:
                            continue
                        checked.add(key)
                        if best[cat] is None or compare(hist,best[cat][1]) < 0:
                            best[cat] = (int(lo[t])+len(used), hist,
                                         (j,copied,int(rank[t]),V,used))
    print("d",d,"profiles",profiles,"labeled edge selections [all, rank>=5]",counts)
    for cat,rec in enumerate(best):
        if rec:
            _,hist,(j,c,r,V,E) = rec
            print(" category",cat,"min R products",sorted(hist.items()),
                  "sign(R-d)",compare(hist,Counter({1:d})),
                  "swap positions (zero-based)",j,j+1,"copied mask",c,"rank",r)
            if d in (3,6):
                print("  vertex masks",V,"selected edges (indices)",E)
    print(flush=True)

for d in (3,4,5,6,8,12):
    solve(d)
```
