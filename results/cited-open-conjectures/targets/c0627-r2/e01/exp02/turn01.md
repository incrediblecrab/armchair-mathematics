```python
from itertools import combinations, permutations, product
from collections import Counter
from math import comb
import numpy as np

def caps(d, total):
    return [p + (total-sum(p),) for p in product(range(d), repeat=4)
            if 0 <= total-sum(p) < d]

def witnesses(V, d):
    B = np.indices((d,)*5, dtype=np.int16).reshape(5,-1).T
    A = (-B @ V) % d
    ok = A.sum(axis=1) + B.sum(axis=1) == 4*d
    return A[ok], B[ok]

extras = [v for v in range(16) if v.bit_count() >= 2]
unseen = set(combinations(extras, 5))
orbits = []
while unseen:
    s = min(unseen)
    orb = {tuple(sorted(sum(((v >> i) & 1) << p[i] for i in range(4))
                        for v in s)) for p in permutations(range(4))}
    assert orb <= unseen
    unseen -= orb
    orbits.append((s, len(orb)))

actual = caps(9, 36)
rounded = {d:caps(d,4*d-4) for d in (3,9)}
choose = np.array([[comb(i,j) if j<=i else 0 for j in range(9)]
                   for i in range(9)], dtype=np.int64)
lo = hi = example = None
checked = zeros = 0
fail = Counter()
first_fail = {}
for s, orbit_size in orbits:
    V = np.array([[(v>>i)&1 for i in range(4)] for v in s], dtype=np.int16)
    for d in (3,9):
        A,B = witnesses(V,d)
        covered = np.zeros((d,)*5, dtype=bool)
        covered[tuple(B.T)] = True
        for j in range(5):
            np.logical_or.accumulate(covered,axis=j,out=covered)
        bad = [c for c in rounded[d] if not covered[c]]
        fail[d] += len(bad)*orbit_size
        if bad:
            first_fail.setdefault(d,(s,bad[0]))
        if d == 9:
            basis_ways = choose[8,A].prod(axis=1)
            for m in actual:
                ways = basis_ways * choose[np.array(m),B].prod(axis=1)
                N = sum(map(int,ways))
                assert (N>0) == bool(covered[m])
                zeros += (N==0)*orbit_size
                checked += orbit_size
                if lo is None or N<lo:
                    lo,example = N,(s,m,int(np.count_nonzero(ways)))
                if hi is None or hi<N:
                    hi = N
print("supports, coordinate orbits, actual profiles/support:",sum(w for _,w in orbits),len(orbits),len(actual))
print("q=9: sequences, zero counts, min N36, max N36, minimizer (bitmasks,m,#count-vectors):",checked,zeros,lo,hi,example)
for d in rounded:
    print("scaled denominator, minimal cap profiles/support, failures among all supports, first failure:",
          d,len(rounded[d]),fail[d],first_fail.get(d))
```
