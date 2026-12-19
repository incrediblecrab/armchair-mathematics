```python
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

def relaxed(n, B, satellites):
    # f[z] counts S containing every translate indexed by z.
    unions = [0] * 256
    req = satellites + [B]
    for z in range(1, 256):
        bit = z & -z
        unions[z] = unions[z-bit] | req[bit.bit_length()-1]
    w = np.array([1 << (n-u.bit_count()) for u in unions], dtype=np.int64)
    for i in range(8):
        h = 1 << i
        v = w.reshape(-1, 2*h)
        v[:, :h] -= v[:, h:]
    assert w.min() >= 0 and w.sum() == 1 << n
    I = np.flatnonzero(w[128:])
    O = np.array([s for s in range(128) if s.bit_count() >= 3 and w[s]], dtype=int)
    if not len(O):
        return 0
    j, k = np.nonzero((O[:, None] & I[None, :]) == 0)
    profit = int(w[O].sum())
    edges = (np.r_[np.full(len(O), 256), O[j], 128+I],
             np.r_[O, 128+I[k], np.full(len(I), 257)])
    caps = np.r_[w[O], np.full(len(j), profit+1), w[128+I]]
    g = coo_matrix((caps, edges), shape=(258, 258)).tocsr()
    return profit - int(maximum_flow(g, 256, 257).flow_value)

def image(mask, size, a, b):
    return sum(1 << ((a*i+b) % size) for i in range(size) if mask >> i & 1)

# In Z/8, a two-row model with row length m=4 has precisely seven
# nonpivot shifts. Determine whether this interpretation gives fourteen.
seen, hits = set(), []
for B in range(1, 256):
    if B in seen:
        continue
    seen.update(image(B, 8, a, b) for a in (1, 3, 5, 7) for b in range(8))
    g = relaxed(8, B, [image(B, 8, 1, t) for t in range(1, 8)])
    if g:
        hits.append((g, B))
print("Z/8, seven nonpivot shifts:", len(hits), sorted(hits, reverse=True), flush=True)

# The Z/7 x Z/4 reconstruction also allows the two occupied rows
# to be length four rather than length seven. Enumerate both conventions,
# degenerate one-row targets included, without double-counting those targets.
def shift(mask, j, s):
    r = 0
    for y in range(4):
        row = (mask >> (7*y)) & 127
        r |= (((row << j) | (row >> (7-j))) & 127) << (7*((y+s) % 4))
    return r

def reps(L):
    seen = set()
    for a in range(1 << L):
        for b in range(max(a, 1), 1 << L):
            if (a, b) in seen:
                continue
            units = (1, 3) if L == 4 else range(1, 7)
            seen.update(tuple(sorted((image(a, L, u, v), image(b, L, u, v))))
                        for u in units for v in range(L))
            yield a, b

def rowmask(L, x, r):
    if L == 7:
        return x << (7*r)
    return sum(1 << (r+7*y) for y in range(4) if x >> y & 1)

U = (1 << 28) - 1
for L in (4, 7):
    for complement in (False, True):
        for d in ((1,) if L == 4 else (1, 2)):
            out = []
            for a, b in reps(L):
                if not a and d != 1:
                    continue
                B = rowmask(L, a, 0) | rowmask(L, b, d)
                if complement:
                    B ^= U
                vals = tuple(relaxed(28, B, [shift(B, j, s) for j in range(7)])
                             for s in range(4))
                if max(vals):
                    out.append((a, b, vals))
            print("row length", L, "rows of", "D" if complement else "B",
                  "separation", d,
                  "positive nonpivot cosets", sum(max(v[1:]) > 0 for _, _, v in out),
                  "positive pivot coset", sum(v[0] > 0 for _, _, v in out))
            print("row masks; relaxed gains at offsets 0,1,2,3:",
                  sorted(out, key=lambda x: -max(x[2])), flush=True)
```
