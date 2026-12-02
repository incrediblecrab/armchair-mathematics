```python
import numpy as np
from itertools import groupby
from math import comb

P = 65537

def comps(d, n):
    if n == 1:
        yield (d,)
    else:
        for i in range(d + 1):
            for tail in comps(d - i, n - 1):
                yield (i,) + tail

def runs(indices):
    out = []
    for _, g in groupby(enumerate(sorted(indices)), lambda t: t[1] - t[0]):
        v = [x for _, x in g]
        out.append(str(v[0]) if len(v) == 1 else f"{v[0]}-{v[-1]}")
    return ",".join(out)

def eliminate(A):
    B = A.copy()
    ids = list(range(len(B)))
    rank, prod, cols = 0, 1, []
    for c in range(B.shape[1]):
        hits = np.flatnonzero(B[rank:, c])
        if not len(hits):
            continue
        s = rank + int(hits[0])
        if s != rank:
            B[[rank, s]] = B[[s, rank]]
            ids[rank], ids[s] = ids[s], ids[rank]
        pivot = int(B[rank, c])
        prod = prod * pivot % P
        cols.append(c)
        idx = rank + 1 + np.flatnonzero(B[rank + 1:, c])
        if len(idx):
            f = B[idx, c] * pow(pivot, -1, P) % P
            B[idx, c:] = (B[idx, c:] - f[:, None] * B[rank, c:]) % P
        rank += 1
        if rank == len(B):
            break
    rows = ids[:rank]
    # The pivot product uses pivot-order rows; report the sorted-row minor.
    inversions = sum(sum(t < s for t in rows[i + 1:]) for i, s in enumerate(rows))
    return sorted(rows), cols, (-prod if inversions % 2 else prod) % P

for n in (4, 5):
    r = (0, 1, 3, 6, 10)[:n]
    d = n * (n - 1) // 2
    C = list(comps(d, n))
    index = {a: i for i, a in enumerate(C)}
    R = [(k, b) for k in (1, 2) for b in comps(d - k, n)]
    A = np.zeros((len(R), len(C)), dtype=np.int64)
    for i, (k, b) in enumerate(R):
        for j in range(n):
            a = list(b)
            a[j] += k
            A[i, index[tuple(a)]] = 1 + r[j] + 11 * b[j]
    assert len(C) == comb(d + n - 1, n - 1)
    rows, cols, det = eliminate(A)
    assert det and eliminate(A[np.ix_(rows, cols)])[2] == det
    print(f"n={n} r={r} ordinary_degree={11*d+sum(r)} shape={A.shape}")
    print(f"rank={len(cols)} nullity={len(C)-len(cols)} sorted_minor_det_mod_{P}={det}")
    print("omitted rows (0-based inclusive ranges):", runs(set(range(len(R))) - set(rows)) or "none")
    print("omitted columns (0-based inclusive ranges):", runs(set(range(len(C))) - set(cols)) or "none")
```
