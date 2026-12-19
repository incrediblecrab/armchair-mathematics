```python
from itertools import product, combinations_with_replacement
from collections import Counter
import numpy as np

def allocations(n):
    return [tuple(t.count(i) for i in range(8))
            for t in combinations_with_replacement(range(8), n)]

D, B = allocations(6), allocations(3)
profiles = {tuple(sorted(zip(d, b))) for d in D for b in B}
print("labeled (deficit,block) allocations:", len(D) * len(B))
print("joint allocation classes under S8:", len(profiles))

# First search for a stronger witness: x <= 8-d with 18 <= sum(x) <= 45.
# Any such x works for EVERY block allocation, by adding (45-sum(x))/9 blocks.
caps = 8 - np.array(D, dtype=np.int16)
V = np.array(list(product(range(3), repeat=2)), dtype=np.int16)
GL = []
for a,b,c,d in product(range(3), repeat=4):
    if (a*d-b*c) % 3:
        GL.append(tuple(3*((a*x+b*y)%3) + ((c*x+d*y)%3) for x,y in V))
assert len(GL) == 48

seen = set()
survivors = set()
row_orbits = tested = mod3_misses = 0
for R in combinations_with_replacement(range(9), 8):
    if R in seen:
        continue
    rows = V[list(R)]
    if np.any(rows.sum(axis=0) % 3):
        continue
    if not any((x*v-y*u) % 3 for x,y in rows for u,v in rows):
        continue
    images = [tuple(sorted(p[w] for w in R)) for p in GL]
    seen.update(images)
    stabilizer = [p for p,im in zip(GL, images) if im == R]
    row_orbits += 1
    X = 3*((V @ rows.T) % 3)  # all nine z=3v, already as residues modulo 9
    totals = X.sum(axis=1)
    assert np.all(totals % 9 == 0)
    X = X[(18 <= totals) & (totals <= 45)]
    hit = (X[:,None,:] <= caps[None,:,:]).all(axis=2).any(axis=0)
    tested += len(D)
    mod3_misses += int((~hit).sum())
    for i in np.flatnonzero(~hit):
        d = D[i]
        # The integer 7*w+d records both a row and its attached deficit.
        key = min(tuple(sorted(7*p[w]+di for w,di in zip(R,d)))
                  for p in stabilizer)
        survivors.add(key)

shape = lambda key: tuple(sorted((t%7 for t in key if t%7), reverse=True))
print("spanning zero-row-sum reduction orbits:", row_orbits)
print("reduction-orbit x labeled-deficit tests:", tested)
print("misses before stabilizer quotient:", mod3_misses)
print("inequivalent residual lift problems:", len(survivors))
print("residual classes by deficit partition:", sorted(Counter(map(shape, survivors)).items()))
print("normalized mod-9 assignments for an exhaustive lift check:", len(survivors)*9**5)
```
