```python
from itertools import product
from collections import Counter
import numpy as np
from scipy.sparse import coo_matrix
from scipy.sparse.csgraph import maximum_flow

N = 1 << 16
mask = N - 1
S, T = 0x007f, 0x3f83
X = 3 | (3 << 2) | (15 << 7)
Y = mask ^ X
pc = np.array([i.bit_count() for i in range(N)], dtype=np.int16)
z = np.arange(N, dtype=np.int32)
P = (pc[z & X] >= 5) & (pc[z & Y] <= 3)
F = P.copy()
for s in (S, T):
    F &= (pc[z & s] >= 2) & (pc[mask ^ (z | s)] >= 2)
F[[S, T]] = True
print("balanced product / deleted / added / seeded family:",
      int(P.sum()), int((P & ~F).sum()), int((F & ~P).sum()), int(F.sum()), flush=True)

def count_small_intersections(f):
    down = f.astype(np.int32)
    for i in range(16):
        t = down.reshape(-1, 2, 1 << i)
        t[:, 1, :] += t[:, 0, :]
    c = mask ^ z
    out = down[c].copy()
    for i in range(16):
        j = (z & (1 << i)) != 0
        out[j] += down[c[j] | (1 << i)] - down[c[j]]
    return out

one = count_small_intersections(F)
zero = count_small_intersections(F[::-1])[::-1]
assert np.all(one[F] == 0) and np.all(zero[F] == 0)
adds = np.flatnonzero(~F & (one == 0) & (zero == 0))
print("all possible single additions:", len(adds), adds[:30].tolist(), flush=True)

# Can a shift hide the forced pair in the no-outsider branch?
# If S_ij(F) is contained in the balanced product but F is not,
# the only ambiguous slots have one of i,j occupied. Delete i in X,
# j in Y. Encode the remaining 7+7 bits by X omissions U and Y
# inclusions V. A slot in the product but not its transposition has
# |U|,|V|<=3, max(|U|,|V|)=3, and orientation 10. Its preimage
# can be 10 or 01, not both. Opposite orientations conflict exactly
# on the edges constructed below.
small = [v for v in range(128) if v.bit_count() <= 3]
slots = [(u,v) for u,v in product(small, repeat=2)
         if max(u.bit_count(), v.bit_count()) == 3]
n = len(slots)
u, v = np.array(slots, dtype=np.int16).T
topu, topv = pc[u] == 3, pc[v] == 3
edge = ((u[:, None] & u) == 0) & ((v[:, None] & v) == 0)
edge &= (topu[:, None] & topu) | (topv[:, None] & topv)
ii, jj = np.nonzero(edge)
root = slots.index((7,7))
print("boundary slots / edges / min degree / root degree:", n, len(ii)//2,
      int(edge.sum(axis=1).min()), int(edge[root].sum()), flush=True)

# Exact vertex-disjoint paths: in -> out has capacity 1 at each slot.
# Keep one target per orbit under the stabilizer of root (7,7).
i = np.arange(n, dtype=np.int32)
rows = np.concatenate((2*i, 2*ii+1))
cols = np.concatenate((2*i+1, 2*jj))
cap = coo_matrix((np.ones(len(rows), dtype=np.int32), (rows, cols)),
                 shape=(2*n, 2*n)).tocsr()
reps = {}
for k,(a,b) in enumerate(slots):
    if k != root:
        key = (a.bit_count(), (a&7).bit_count(), b.bit_count(), (b&7).bit_count())
        reps.setdefault(key,k)
hist = Counter()
for k in reps.values():
    src, dst = 2*root+1, 2*k
    result = maximum_flow(cap, src, dst)
    f = result.flow
    assert (f + f.T).nnz == 0 and (f-cap).max() <= 0
    net = np.asarray(f.sum(axis=1)).ravel()
    t = int(result.flow_value)
    assert net[src] == t and net[dst] == -t
    net[[src,dst]] = 0
    assert not net.any()
    hist[t] += 1
print("exact verified flow values (value: target orbit count):", dict(sorted(hist.items())))
print("root orbit size:", int((topu & topv).sum()), flush=True)
# If min(hist)>=104, deleting <=103 slots leaves a surviving root
# of type (3,3), connected to all surviving vertices by the flows.
# All surviving slots must therefore use the same orientation.
# Reversing shifts one at a time then preserves containment in SOME
# balanced product for every family of size at least 8649-103.
# The two seeds cannot coexist in one, so only outsider leaves matter.
```
