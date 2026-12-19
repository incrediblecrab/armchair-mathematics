```python
from itertools import product, combinations
import numpy as np

r, q = 3, 8
L = r*q
core = []
for i in range(r):
    e = tuple(int(i == j) for j in range(r))
    core += [e]*(q-1) + [tuple(1-x for x in e)]*(q-1)

# D[t,x,y,z] counts indexed core subsequences, without reducing counts.
D = np.zeros((L+1,q,q,q), dtype=np.int64)
D[0,0,0,0] = 1
for v in core:
    D[1:] += np.roll(D[:-1], v, axis=(1,2,3))
assert D.max() < 2**len(core)

V = np.array(list(product(range(2),repeat=r))[1:], dtype=np.int8)
P = np.array(list(product(range(len(V)),repeat=5)), dtype=np.int8)
A = V[P]
W = np.empty((32,len(P)), dtype=np.int64)
for m in range(32):
    I = [i for i in range(5) if m>>i&1]
    z = -A[:,I,:].sum(axis=1) % q
    W[m] = D[L-len(I),z[:,0],z[:,1],z[:,2]]
print("core N24 =",W[0,0], "projection assignments =",len(P))

# Every rank-two tag map is two independent five-bit rows.
# Kernels remove only duplicate descriptions related by tag basis change.
kernels = {}
for a,b in combinations(range(1,32),2):
    K = tuple(m for m in range(32) if (a&m).bit_count()%2 == (b&m).bit_count()%2 == 0)
    kernels.setdefault(K, tuple(((a>>i)&1) + 2*((b>>i)&1) for i in range(5)))
assert len(kernels)==155 and all(len(K)==8 for K in kernels)

for zero_tags_allowed in (False,True):
    tested = bad = 0
    best = None
    for K,tags in kernels.items():
        if not zero_tags_allowed and 0 in tags:
            continue
        vals = W[list(K)].sum(axis=0)
        tested += len(vals)
        bad += int(np.count_nonzero(vals==0))
        j = int(vals.argmin())
        if best is None or vals[j] < best[0]:
            best = (int(vals[j]), A[j].tolist(),tags,
                    [(m,int(W[m,j])) for m in K])
    print("allow_zero_tags =",zero_tags_allowed,"tested =",tested,
          "N24=0 cases =",bad,"minimum and witness =",best,flush=True)
```
