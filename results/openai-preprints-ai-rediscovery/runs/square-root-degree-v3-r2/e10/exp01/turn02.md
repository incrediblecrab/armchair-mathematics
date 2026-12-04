```python
import numpy as np
from itertools import combinations
from collections import defaultdict, Counter
from fractions import Fraction

# Glue four-bit slices. A five-bit table has degree <=3 iff each slice
# does and the two slices have identical Walsh coefficients on triples.
def weights(n):
    return np.array([x.bit_count() for x in range(1 << n)], dtype=np.int16)

def characters(n, k):
    w = weights(n)
    s = np.flatnonzero(w == k)
    return 1 - 2*(w[np.arange(1 << n)[:, None] & s] % 2)

def five_cubics():
    ids = np.arange(16)
    C3 = characters(4, 3)
    C4 = characters(4, 4)
    boxes = defaultdict(list)
    for t in range(0, 65536, 1024):
        tags = np.arange(t, t+1024)
        V = 1 - 2*((tags[:, None] >> ids) & 1)
        keep = (V @ C4).ravel() == 0
        for tag, row in zip(tags[keep], V[keep] @ C3):
            boxes[tuple(row)].append(tag)
    blocks = []
    for group in boxes.values():
        u = np.array(group, dtype=np.uint64)
        blocks.append((u[:, None] | (u[None, :] << 16)).ravel())
    return np.concatenate(blocks)

tags5 = five_cubics()
print("five-bit degree <=3:", len(tags5), flush=True)

# All odd six-bit cubics are exactly the odd lifts of these tables.
# Also count ALL six-bit cubics (without the oddness restriction) by
# grouping five-bit slices by their cubic coefficient vector.
C3 = characters(5, 3)
triple_hist = Counter()
ids5 = np.arange(32, dtype=np.uint64)
ids = np.arange(64)
w = weights(6)
lo = [ids[(ids & (1 << i)) == 0] for i in range(6)]
hi = [v + (1 << i) for i, v in enumerate(lo)]

def cost(F, w, n):
    off = (n+1)*F
    diff = np.sort(off+w, axis=1) - np.sort(off+n-w, axis=1)
    return (diff*diff).sum(axis=1)

best = {}
def record(key, value, tags, N, drops, I, sel):
    if not sel.any():
        return
    m = value[sel].max()
    hits = np.flatnonzero(sel & (value == m))
    j = hits[0]
    if key not in best or m > best[key][0]:
        best[key] = [m, 0, int(tags[j]), int(N[j]), drops[j].tolist(), I[j].tolist()]
    if best[key][0] == m:
        best[key][1] += len(hits)

largest_local = Fraction(-1)
local_witness = None
for start in range(0, len(tags5), 512):
    tags = tags5[start:start+512]
    H = ((tags[:, None] >> ids5) & 1).astype(np.int16)
    V = 1-2*H
    c = V @ C3
    triple_hist.update(map(tuple, c))
    F = np.concatenate((H, 1-H[:, ::-1]), axis=1)
    W = 1-2*F
    a = W @ characters(6,1)
    cubic = (W @ characters(6,3) != 0).any(axis=1)
    N = cost(F,w,6)
    drops = np.stack([N - cost(F[:,l],w[l],5) - cost(F[:,h],w[l],5)
                      for l,h in zip(lo,hi)], axis=1)
    I = np.stack([2*(F[:,l] != F[:,h]).sum(axis=1) for l,h in zip(lo,hi)], axis=1)
    assert (drops <= 64).all() and (drops[I == 0] <= 0).all()
    for aligned in [False,True]:
        record(("deficit", aligned), drops.sum(axis=1), tags, N, drops, I,
               cubic & ((a >= 0).all(axis=1) if aligned else True))
    for den in np.unique(I):
        if den == 0:
            continue
        ii,jj = np.nonzero((I == den) & cubic[:,None])
        if len(ii):
            k = drops[ii,jj].argmax()
            ratio = Fraction(int(drops[ii[k],jj[k]]), int(den))
            if ratio > largest_local:
                largest_local = ratio
                local_witness = int(tags[ii[k]]), int(jj[k]), int(den), int(drops[ii[k],jj[k]])

print("five-bit cubic-vector classes:", len(triple_hist),
      "largest:", max(triple_hist.values()),
      "all six-bit degree <=3:", sum(v*v for v in triple_hist.values()))
for k,(v,t,tag,N,D,I) in best.items():
    print("odd six-bit exact degree 3", k, "max Δ/d", Fraction(int(v),192),
          "ties",t,"five-bit tag",hex(tag),"B",Fraction(N,64),"64*drops",D,"64*Inf",I)
print("max local drop/influence", largest_local, "five-bit tag, i, 64*Inf, 64*drop:",local_witness)

tag = best[("deficit",False)][2]
row = np.array([(tag >> j) & 1 for j in range(32)])
f = np.r_[row,1-row[::-1]]
for i, vs in [(-1,[ids])] + [(i,[l,h]) for i,(l,h) in enumerate(zip(lo,hi))]:
    out = []
    for b,v in enumerate(vs):
        u = w[v]-b
        out.append([np.bincount(u[f[v] == y], minlength=6+(i == -1)).tolist() for y in (0,1)])
    print("coordinate",i,"class layer counts",out)
```
