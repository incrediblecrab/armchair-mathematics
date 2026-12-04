```python
import numpy as np
from itertools import combinations

def exceptional(m, s):
    L, R = m-s, s+1
    for i, j in combinations(range(3), 2):
        k = [0]*5
        k[i] = k[j] = m
        yield tuple(k)
    for i in range(3):
        for d, e in ((L-1, R), (L, R-1)):
            k = [0, 0, 0, d, e]
            k[i] = m
            yield tuple(k)

def census(m):
    # For each (v,d,e) = (k2,k4,k5), height determines k3 uniquely
    # in [0,m]. Cardinality then determines k1.
    n = 2*m
    c, d, e, v = (t.astype(np.int16) for t in
                   np.ogrid[:m, :m, :m, :m+1])
    parity = ((v+d+e) % 2 == 0)
    missing = n-v-d-e
    ce = (1+2*c)*e
    bs, cs = np.ogrid[:m, :m]
    offdiag = bs != cs
    best = None
    tested = retained = 0
    for a in range(m):
        B = np.empty((m-2, m, m), dtype=np.int64)
        for b in range(m):
            w = (-(2*a*v + (1+2*b)*d + ce)) % n
            valid = parity & (w <= m) & (w <= missing) & (missing <= w+m)
            pref = valid.sum(axis=3).cumsum(axis=1).cumsum(axis=2)
            for s in range(1, m-1):
                B[s-1, b] = pref[:, m-s, s+1]
        for s in range(1, m-1):
            H = np.zeros((m,m), dtype=np.int64)
            for _, v0, w0, d0, e0 in exceptional(m,s):
                if (v0+d0+e0) % 2 == 0:
                    H += ((2*a*v0+w0+(1+2*bs)*d0+(1+2*cs)*e0) % n == 0)
            gap = B[s-1] - H
            assert np.all(B[s-1][offdiag] >= 1) and np.all(gap[offdiag] >= 0)
            if m % 2:
                assert not np.any(H)
            tested += m*(m-1)
            retained += np.count_nonzero((gap == 0) & offdiag)
            np.fill_diagonal(gap, np.iinfo(gap.dtype).max)
            b,c0 = map(int, np.unravel_index(gap.argmin(), gap.shape))
            rec = tuple(map(int,(gap[b,c0],s,a,b,c0,B[s-1,b,c0],H[b,c0])))
            if best is None or rec < best:
                best = rec
    print(m, tested, retained, best, flush=True)

print("m | labelled (s,a,b,c) tested | retained B=H | min (B-H,s,a,b,c,B,H)")
for m in [*range(3,17),18,20,22,24]:
    census(m)
```
