```python
from itertools import product, permutations
from collections import Counter
import numpy as np

def profiles(b, C, A, B):
    A = b * np.asarray(A, dtype=np.int16)
    B = b * np.asarray(B, dtype=np.int16)
    ok = np.ones((len(C), len(A), len(B)), dtype=bool)
    for mask in range(1, 8):
        I = [i for i in range(3) if mask >> i & 1]
        cap = C[:, I, :].sum(axis=1)
        # Exact integral-flow cut criterion for the chosen row subset.
        supply = np.minimum(cap[:, None, :], B[None, :, :]).sum(axis=2)
        demand = A[:, I].sum(axis=1)
        ok &= demand[None, :, None] <= supply[:, None, :]
    return ok

def scan(b, loss):
    rows = [[] for _ in range(loss + 1)]
    for v in product(range(b), repeat=4):
        if sum(v) <= loss:
            rows[sum(v)].append(v)
    A0 = sorted(set(permutations((1, 2, 2))))
    B0 = sorted(set(permutations((1, 1, 1, 2))))
    A = [x for x in product(range(4), repeat=3) if sum(x) == 5]
    B = [x for x in product(range(3), repeat=4) if sum(x) == 5]
    total = missed = 0
    fullhist = Counter()
    types = Counter()
    first = None
    for a in range(loss + 1):
        for d in range(a + 1):
            e = loss - a - d
            if not 0 <= e <= d:
                continue
            V = [v for v in rows[a] if tuple(sorted(v)) == v]
            if not V or not rows[d] or not rows[e]:
                continue
            L = np.empty((len(V), len(rows[d]), len(rows[e]), 3, 4), dtype=np.int16)
            L[..., 0, :] = np.asarray(V)[:, None, None, :]
            L[..., 1, :] = np.asarray(rows[d])[None, :, None, :]
            L[..., 2, :] = np.asarray(rows[e])[None, None, :, :]
            C = (b - 1 - L).reshape(-1, 3, 4)
            total += len(C)
            C = C[~profiles(b, C, A0, B0).any(axis=(1, 2))]
            if not len(C):
                continue
            missed += len(C)
            ok = profiles(b, C, A, B)
            fullhist.update(map(int, ok.sum(axis=(1, 2))))
            for c, f in zip(C, ok):
                kinds = {(tuple(sorted(A[i])), tuple(sorted(B[j])))
                         for i, j in zip(*np.nonzero(f))}
                types.update(kinds)
                if not kinds and first is None:
                    first = c.tolist()
    print("b,loss:", b, loss, "representatives:", total,
          "missed by initial 12 profiles:", missed,
          "full-profile histogram on those missed:", dict(sorted(fullhist.items())),
          "number of missed tables rescued by margin type:", dict(sorted(types.items())),
          "first table missed by all profiles:", first, flush=True)

scan(3, 2)
scan(9, 17)
```
