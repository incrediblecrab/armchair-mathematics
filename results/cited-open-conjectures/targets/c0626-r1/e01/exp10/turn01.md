```python
from itertools import product
from collections import Counter
import numpy as np

def scan(b, loss):
    # A selected unit represents q/b copies of a cell, always divisible by 3
    # in the ranges tested. Thus this tests E=0 independently of every tag.
    # Capacities are b-1 minus the entries of a nonnegative loss table.
    rows = [[] for _ in range(loss + 1)]
    for v in product(range(b), repeat=4):
        if sum(v) <= loss:
            rows[sum(v)].append(v)

    hist = Counter()
    bad = None
    for a in range(loss + 1):
        for d in range(a + 1):
            e = loss - a - d
            if not 0 <= e <= d:
                continue
            # Sort row losses by total, then permute columns to sort row 0.
            first = [v for v in rows[a] if tuple(sorted(v)) == v]
            if not first or not rows[d] or not rows[e]:
                continue
            n0, n1, n2 = len(first), len(rows[d]), len(rows[e])
            L = np.empty((n0, n1, n2, 3, 4), dtype=np.int16)
            L[:, :, :, 0, :] = np.array(first)[:, None, None, :]
            L[:, :, :, 1, :] = np.array(rows[d])[None, :, None, :]
            L[:, :, :, 2, :] = np.array(rows[e])[None, None, :, :]
            C = (b - 1 - L).reshape(-1, 3, 4)
            # ok[:, i, j]: row i demands b, other rows 2b;
            # column j demands 2b, other columns b. Both totals are 5b.
            ok = np.ones((len(C), 3, 4), dtype=bool)
            for mask in range(1, 8):
                I = [i for i in range(3) if mask >> i & 1]
                cap = C[:, I, :].sum(axis=1)
                lo = np.minimum(cap, b)
                supply = lo.sum(axis=1)[:, None] + np.minimum(cap, 2*b) - lo
                demand = np.array([b*(2*len(I) - int(i in I)) for i in range(3)])
                # All bipartite flow cuts, minimizing over the column side.
                ok &= supply[:, None, :] >= demand[None, :, None]
            counts = ok.sum(axis=(1, 2))
            hist.update({i: int(v) for i, v in enumerate(np.bincount(counts, minlength=13)) if v})
            if bad is None and np.any(counts == 0):
                bad = C[np.flatnonzero(counts == 0)[0]].tolist()
    print("b =", b, "total loss =", loss, "representatives =", sum(hist.values()),
          "histogram (#feasible profiles : #tables) =", dict(sorted(hist.items())),
          "first uncovered capacity =", bad, flush=True)

# Write d_ij=q-1-m_ij. Then sum d=2q-11. In units u=q/b the
# capacity is b-1-floor(d_ij/u). By monotonicity only the largest
# total rounded loss needs checking: smaller losses can be padded.
scan(3, 2)   # q=9, u=3, floor((2q-11)/u)=2
scan(9, 17)  # all q=3^a >=27, u=q/9, (2q-11)/u <18
```
