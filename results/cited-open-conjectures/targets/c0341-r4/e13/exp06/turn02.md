```python
import itertools as it
from collections import Counter
import numpy as np

S = [(0,1),(1,2),(0,2)]
E = [(1,3),(2,3),(0,4),(2,4),(0,5),(1,5),(3,4),(3,5),(4,5)]
L = (1,2,3,5,7)
suffix = np.array(list(it.product(L, repeat=6)), dtype=np.uint8).T
triangles = [((a,b),(a,c),(b,c)) for a,b,c in it.combinations(range(6),3)
             if all(e in S+E for e in ((a,b),(a,c),(b,c)))]

# Independent odd-girth check. A shortest odd closed walk is a simple
# odd cycle; in a subdivision every such cycle passes through a branch.
# Thus minimizing over the six branch parity mates gives the global minimum.
tested = survivors = eligible = 0
signature_counts = Counter()
for prefix in it.product(L, repeat=3):
    lengths = dict(zip(S+E, (3,5,5)+prefix+tuple(suffix)))
    keep = np.ones(suffix.shape[1], dtype=bool)
    for tri in triangles:
        d = sum(lengths[e] for e in tri)
        keep &= (d >= 13) | (d % 2 == 0)
    tested += keep.size
    n = int(keep.sum())
    survivors += n
    if n == 0:
        continue
    D = np.full((12,12,n), 63, dtype=np.uint8)
    for i in range(12):
        D[i,i] = 0
    for (u,v), raw in lengths.items():
        d = raw[keep] if isinstance(raw,np.ndarray) else raw
        for p,q in it.product(range(2),repeat=2):
            D[2*u+p,2*v+q] = D[2*v+q,2*u+p] = np.where(d%2 == p^q,d,63)
    for i in range(12):
        np.minimum(D, D[:,i:i+1,:]+D[i:i+1,:,:], out=D)
    g = np.minimum.reduce([D[2*i,2*i+1] for i in range(6)])
    assert np.all(g <= 13)
    ok = g == 13
    eligible += int(ok.sum())
    if not ok.any():
        continue
    # Distances for both parities on each ordered seam edge, followed by
    # odd return distances. These determine the full lifted seam metric.
    sig = np.stack([D[2*u,2*v+p,ok] for u,v in S for p in (0,1)]
                   + [D[2*u,2*u+1,ok] for u in range(3)],axis=1)
    keys, counts = np.unique(sig,axis=0,return_counts=True)
    for k,c in zip(keys,counts):
        signature_counts[tuple(map(int,k))] += int(c)

print("tested, passed triangle filter, passed global parity distance:",
      tested, survivors, eligible)
print("lifted seam distance signatures:", dict(signature_counts))
assert signature_counts == {(10,3,8,5,8,5,13,13,13):107097}
# With the seam-only distances unchanged, every excursion between seam
# branches in a mixed cycle can be replaced by a no-longer seam walk of
# the same parity. Hence no eligible double acquires an odd cycle <13.
print("ordered eligible doubles per identification:", eligible**2,
      "including both length-preserving identifications:", 2*eligible**2)
```
