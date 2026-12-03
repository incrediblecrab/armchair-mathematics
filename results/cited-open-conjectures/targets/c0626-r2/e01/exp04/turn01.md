```python
from itertools import combinations
import numpy as np

def state(u, v, w):
    return 9*u + 3*v + w

def edges(masks, b):
    out = []
    for j in range(16):
        chosen = [m for i, m in enumerate(masks) if (j >> i) & 1]
        c = [sum((m >> t) & 1 for m in chosen) for t in range(4)]
        u = (-c[0]-b) % 3
        src = [state(u, v, w) for v in range(3) for w in range(3)]
        dst = [state((v+c[1]) % 3, (w+c[2]) % 3, c[3] % 3)
               for v in range(3) for w in range(3)]
        out.append((len(chosen), src, dst))
    return out

# A[end, degree, start]. Each individual entry counts at most 16**9 walks.
def initial():
    A = np.zeros((27, 19, 27), dtype=np.int64)
    A[:, 0, :] = np.eye(27, dtype=np.int64)
    return A

def step(A, E):
    B = np.zeros_like(A)
    for k, src, dst in E:
        B[dst, k:, :] += A[src, :19-k, :]
    return B

# Independent indexed-subsequence DP over the full group at rank 7.
def direct7(masks):
    F = np.zeros((16,) + (3,)*7, dtype=np.int64)
    F[(0,)*8] = 1
    def add(F, coords):
        F[1:] += np.roll(F[:-1], (1,)*len(coords), axis=tuple(i+1 for i in coords))
    for m in masks:
        for i in range(7):
            add(F, [(i+t) % 7 for t in range(4) if (m >> t) & 1])
    target = (15,) + (0,)*7
    vals = [int(F[target])]
    for d in (5, 6):
        G = F.copy()
        add(G, list(range(d)))
        vals.append(int(G[target]))
    return vals

rows = []
exceptions = []
for masks in combinations(range(1, 16, 2), 4):
    E0, E1 = edges(masks, 0), edges(masks, 1)
    A = initial()
    for i in range(1, 10):
        A = step(A, E0)
        if i == 7:
            base = A[:, 15, :].diagonal().copy()
    pump = A[:, 18, :].diagonal().copy()
    bulk = int(base.sum())
    counts = [bulk]
    A = initial()
    for d in range(1, 7):
        A = step(A, E1)
        if d >= 5:
            B = A
            for _ in range(7-d):
                B = step(B, E0)
            counts.append(bulk + int(B[:, 14, :].trace()))
    assert counts == direct7(masks), (masks, counts, direct7(masks))
    common = [s for s in range(27) if base[s] and pump[s]]
    if not common:
        exceptions.append((masks, counts, np.flatnonzero(base).tolist(),
                           np.flatnonzero(pump).tolist()))
    rows.append((masks, *counts, len(common), int(base[0]), int(pump[0])))

print("Templates:", len(rows), "rank-7 interval choices:", 2*len(rows))
for j, label in enumerate(("bulk N15", "d=5 N15", "d=6 N15",
                           "common seam states", "state-0 base walks",
                           "state-0 pump walks"), start=1):
    lo = min(rows, key=lambda x: x[j])
    hi = max(rows, key=lambda x: x[j])
    print(label, "min", lo[j], lo[0], "max", hi[j], hi[0])
print("Zero full coefficients:", [(x[0], d) for x in rows
                                  for d, v in zip((5, 6), x[2:4]) if v == 0])
print("Templates lacking a common (7,15) and (9,18) bulk-loop seam:", exceptions)
```
