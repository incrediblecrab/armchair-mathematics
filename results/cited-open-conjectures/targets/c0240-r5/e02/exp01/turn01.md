```python
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

# Reconstruct the shortlist: the log gives m=4 but no target masks.
# Use CRT rows in Z/7 x Z/4. Keep adjacent and opposite rows separate.
q, m, n = 7, 4, 28
U = (1 << n) - 1
def rot(x, j):
    return ((x << j) | (x >> (7-j))) & 127

aff = [[sum(1 << ((a*i+b) % 7) for i in range(7) if x >> i & 1)
        for x in range(128)] for a in range(1,7) for b in range(7)]
seen, reps = set(), []
for a in range(1,128):
    for b in range(a,128):
        if (a,b) not in seen:
            reps.append((a,b))
            seen.update(tuple(sorted((f[a], f[b]))) for f in aff)

pop = np.array([i.bit_count() for i in range(256)])
def profile(a,b,d,s,holes):
    p = a | (b << (7*d))
    satellites = [(rot(a,j) << (7*s)) |
                  (rot(b,j) << (7*((s+d)%4))) for j in range(7)]
    if holes:
        p ^= U
        satellites = [x ^ U for x in satellites]
    unions = [0]*128
    for z in range(1,128):
        bit = z & -z
        unions[z] = unions[z-bit] | satellites[bit.bit_length()-1]
    # Bit 7 is the pivot. Superset inversion counts exact signatures,
    # including zero, with the free coordinates in all four rows counted.
    w = np.array([1 << (n - (v | pivot).bit_count())
                  for pivot in (0,p) for v in unions], dtype=np.int64)
    for i in range(8):
        h = 1 << i
        v = w.reshape(-1,2*h)
        v[:,:h] -= v[:,h:]
    assert min(w) >= 0 and sum(w) == 1 << n
    I = np.flatnonzero(w[128:])
    O = np.flatnonzero(w[:128] * (pop[:128] >= 3))
    if not len(O):
        return 0, 0
    j,k = np.nonzero((O[:,None] & I[None,:]) == 0)
    cost = int(w[128+I[np.unique(k)]].sum())
    profit = int(w[O].sum())
    all_gain = profit-cost
    source, sink = 256,257
    rows = np.r_[np.full(len(O),source), O[j], 128+I]
    cols = np.r_[O, 128+I[k], np.full(len(I),sink)]
    cap = np.r_[w[O], np.full(len(j),profit+1), w[128+I]]
    graph = coo_matrix((cap,(rows,cols)),shape=(258,258)).tocsr()
    gain = profit-int(maximum_flow(graph,source,sink).flow_value)
    assert gain >= max(0,all_gain)
    return gain, all_gain

print("nonempty row-pair orbits",len(reps))
for holes in (False,True):
    for d in (1,2):
        results = []
        for a,b in reps:
            vals = [profile(a,b,d,s,holes) for s in (1,2,3)]
            if max(g for g,_ in vals)>0:
                results.append((a,b,vals))
        print("rows of", "D" if holes else "B", "separation",d,
              "positive orbits",len(results),
              "by satellite offset",[sum(v[i][0]>0 for _,_,v in results) for i in range(3)],
              "positive taking all",[sum(v[i][1]>0 for _,_,v in results) for i in range(3)])
        print("positive by row sizes", sorted(Counter(
            tuple(sorted((a.bit_count(),b.bit_count()))) for a,b,_ in results).items()))
        print("shortlist (row masks; cut gains at offsets 1,2,3)",
              [(a,b,[g for g,_ in v]) for a,b,v in
               sorted(results,key=lambda r:-max(g for g,_ in r[2]))[:22]],flush=True)
```
