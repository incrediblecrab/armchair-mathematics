```python
from itertools import combinations, permutations
from collections import Counter
import numpy as np

# Try to cover whole families of automorphisms with exchanges that need
# neither mark nor short term in the final target subsequence. Choose
# (q/4)*x_i and (q/4)*y_i ordinary long terms from the two atoms.
# We need x = -M*y mod 4 and sum(x)+sum(y)=4*r, with digits 0..3.
# At q=8 in rank 6 the short component also requires h dot (y mod 2)=0;
# for q >= 4*d_short that constraint vanishes.
def run(r):
    n = 1 << r
    wt = np.array([i.bit_count() for i in range(n)], dtype=int)
    V = np.arange(n)
    ker = ((wt[V[:, None] & V[None, :]] & 1) == 0)
    def table(cols):
        m = [0]
        for c in cols:
            m += [x ^ c for x in m]
        return m
    row_perms = [table([1 << i for i in p]) for p in permutations(range(r))]
    seen = set()
    nr = 0
    profiles, kernel_profiles = Counter(), Counter()
    bad, badker = [], []
    for cols in combinations(range(1, n), r):
        if cols in seen:
            continue
        m = table(cols)
        if len(set(m)) != n:
            continue
        orbit = {tuple(sorted(p[c] for c in cols)) for p in row_perms}
        seen.update(orbit)
        nr += 1
        m = np.array(m)
        # Write y=b+2t in bit planes. x has low plane M*b and
        # high plane M*t xor c. The carry c depends on b and on the
        # lift of M, but a robust b works for *every* c.
        weights = wt[V] + wt[m[None, :] ^ V[:, None]]  # rows c, columns t
        robust = np.zeros(n, dtype=bool)
        for b in range(n):
            deficit = 4*r - int(wt[b]+wt[m[b]])
            if deficit % 2 == 0:
                robust[b] = np.all(np.any(weights == deficit//2, axis=1))
        mass = len(orbit)
        z = int(robust.sum())
        profiles[z] += mass
        if not z:
            bad.append(cols)
        eligible = ker @ robust.astype(int)
        for a in eligible:
            kernel_profiles[int(a)] += mass
        if np.any(eligible == 0):
            badker.append((cols, np.flatnonzero(eligible == 0).tolist()))
    print("r",r,"unordered parity bases",len(seen),"row+column permutation classes",nr)
    print("number of robust residues -> unordered bases:",sorted(profiles.items()))
    print("number of robust residues in a given kernel -> (basis,form) pairs:",
          sorted(kernel_profiles.items()))
    print("classes needing lift-specific work, unrestricted:",len(bad),"examples",bad[:5])
    print("classes with some hard kernel:",len(badker),"examples",badker[:5])
for r in (3,5):
    run(r)
```
