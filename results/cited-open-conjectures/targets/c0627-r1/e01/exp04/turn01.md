```python
from itertools import combinations, combinations_with_replacement, permutations, product
from collections import Counter
import numpy as np

# A template at modulus m scales by q/m. Its reduced cap is
# m-1-floor(delta_i/(q/m)), so at m=4 the reduced deficits sum to at most 3.
m = 4
edges = list(combinations(range(4), 2))
types = [()] + [(i,) for i in range(4)] + edges
actions = [tuple(types.index(tuple(sorted(p[i] for i in t))) for t in types)
           for p in permutations(range(4))]
A = np.array([[int(i in e) for i in range(4)] for e in edges], dtype=np.int16)
Y = np.array(list(product(range(m), repeat=6)), dtype=np.int16)
X = (-Y @ A) % m
Z = 5*m - X.sum(1) - Y.sum(1)
good = (Z >= 0) & (Z < m)
T = np.column_stack((Z[good], X[good], Y[good])).astype(np.int16)
H = np.array(list(product(range(m), repeat=6)), dtype=np.int16)
def bits(row):
    return int.from_bytes(np.packbits(row, bitorder='little').tobytes(), 'little')
height_masks = []
for batch in np.array_split(H, 32):
    height_masks.extend(bits(row) for row in ((batch @ T[:,5:].T) % m == 0))
odd = H.sum(1) % 2 == 1
print("m=4 templates, heights:", len(T), len(H))
for s in range(4):
    reps = {}
    for ds in combinations_with_replacement(range(11), s):
        key = min(tuple(sorted(p[j] for j in ds)) for p in actions)
        reps[key] = reps.get(key, 0) + 1
    counts = Counter()
    failures = []
    for ds, orbit in reps.items():
        caps = m-1 - np.bincount(ds, minlength=11)
        mask = bits(np.all(T <= caps, axis=1))
        bad = np.array([not (b & mask) for b in height_masks])
        nb = int(bad.sum())
        no = int((bad & odd).sum())
        counts.update(total=orbit*len(H), unresolved=orbit*nb, unresolved_odd=orbit*no)
        if nb:
            failures.append((ds, orbit, nb, no, tuple(map(int,H[np.flatnonzero(bad)[0]]))))
    print("deficit sum", s, "orbits", len(reps), dict(counts))
    print("unresolved orbits (reduced deficit indices, orbit size, all, odd, first height):",
          failures[:45])
```

