```python
from itertools import product
from math import comb
import numpy as np

def digits(base):
    p = base ** np.arange(5, dtype=np.int32)
    return (np.arange(base**5, dtype=np.int32)[:, None] // p) % base

D, T9 = digits(3), digits(9)
L = (127, 130, 132, 135)
for f, A, mult in [
    ([1, 3, 9, 27, 161], [0, 0, 0, 0, 121], 600),
    ([1, 3, 9, 27, 201], [0, 0, 0, 0, 0+162], 2400),
    ([3, 9, 27, 81, 121], [0, 0, 0, 0, 2], 600),
]:
    F9 = (D[f] + 3*D[A]).T
    a9 = (-T9 @ F9.T) % 9
    lens9 = (a9 + T9).sum(axis=1)
    hist9 = np.bincount(lens9, minlength=81)
    assert hist9[44] == hist9[45] == 0
    print("F9 columns:", F9.T.tolist(), "mod-9 orbit:", mult)
    print("  direct unmarked count-vector histogram for lengths 40..49:", hist9[40:50].tolist())

    # t=9v+delta*e_j. The free lift F=F9+9B enters only via B_j=z.
    high = 9*(D @ (F9.T % 3))
    vlen = 9*D.sum(axis=1)
    dom = []
    for j in range(5):
        h = np.zeros((243,4), dtype=np.int32)
        for delta in range(1,9):
            c = delta*(F9[:,j] + 9*D)
            a = (-(c[:,None,:] + high[None,:,:])) % 27
            lens = a.sum(axis=2) + vlen[None,:] + delta
            for i,ell in enumerate(L):
                h[:,i] += (lens == ell).sum(axis=1)
        n = h.sum(axis=1)
        fails = np.flatnonzero(n == 0)
        dom.append(fails)
        print("  column", j+1, "failed / 243:", len(fails),
              "min/max successes:", (int(n.min()), int(n.max())),
              "cases attaining each of", L, ":", (h > 0).sum(axis=0).tolist())
    print("  remaining independent column-lift combinations:", np.prod([len(x) for x in dom], dtype=np.int64))
    if all(len(x) > 0 for x in dom):
        print("  failure domains (first 25 codes each):", [x[:25].tolist() for x in dom])
```
