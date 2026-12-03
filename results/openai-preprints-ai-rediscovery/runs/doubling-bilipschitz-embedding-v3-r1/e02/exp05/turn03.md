```python
from itertools import product
from fractions import Fraction
import numpy as np

# Reconstruct the two-scale witnesses with integer weights, without an LP
# solver. Coordinates of endpoints are in sixteenths; atoms have side 2.
for h in range(5):
    n = 5
    coverage = np.zeros((8,)*n + (n,), dtype=np.int16)
    endpoints = set()
    chords = 0

    def chord(i, axis, transverse):
        global chords
        def insert(v, x):
            return v[:i] + (x,) + v[i:]
        for e in (axis.start, axis.stop):
            endpoints.add(insert(tuple(a+b for a,b in transverse), 2*e))
        cuts = tuple(slice(a,b) for a,b in transverse)
        coverage[insert(cuts, axis) + (i,)] += 1
        chords += 1

    for i in range(n):
        for v in product(range(2), repeat=n-1):
            if sum(v) <= max(1,h):
                chord(i, slice(0,8), tuple((2*j,2*j+2) for j in v))
        for arm in range(n-1):
            for v in product(range(4), repeat=n-1):
                if sum(j >= 2 for j in v) <= h:
                    t = tuple(j + 4*(l==arm) for l,j in enumerate(v))
                    chord(i, slice(0,4), tuple((j,j+1) for j in t))

    score = Fraction(int(coverage.sum()), int(coverage.max(axis=-1).sum()))
    X = np.array(sorted(endpoints), dtype=int)
    reps = {tuple(sorted(v)) for v in endpoints}
    # M[T] = largest cardinality of an intrinsic ball just above sqrt(T).
    # All endpoints are possible half-ball centres. Coordinate permutations
    # preserve the set, so one representative per orbit suffices.
    M = np.zeros(5*16**2+1, dtype=int)
    for x in reps:
        q = ((X-np.array(x))**2).sum(axis=1)
        M = np.maximum(M, np.bincount(q, minlength=len(M)).cumsum())
    T = np.arange(len(M))
    half = M[T//4]
    lower = (M + half - 1)//half
    t = int(lower.argmax())
    print("h, chords, R, endpoints, b lower, (T, M[T], M[T//4]):",
          h, chords, score, len(X), lower[t], (t, M[t], half[t]))
```
