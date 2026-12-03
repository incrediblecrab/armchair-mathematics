```python
import numpy as np
from itertools import combinations

p = 3
N = 3**12
pc = np.array([a.bit_count() for a in range(8)], dtype=np.int16)
plus = np.zeros((8, 8), dtype=np.uint8)
for a in range(8):
    for b in range(8):
        for i in range(3):
            for j in range(3):
                if (a >> i) & (b >> j) & 1:
                    plus[a, b] |= 1 << ((i+j) % 3)

def offsets(ids):
    d = [(ids // 3**k) % 3 for k in range(12)]
    A = np.zeros((len(ids), 3, 3), dtype=np.uint8)
    for i in range(3):
        A[:, i, i] = np.choose(d[i], [0, 2, 4])
    t = 3
    for i, j in combinations(range(3), 2):
        for k in range(3):
            A[:, i, j] |= ((d[t] == 1) << k).astype(np.uint8)
            A[:, j, i] |= ((d[t] == 2) << (-k % 3)).astype(np.uint8)
            t += 1
    return A

def gap(A, layers):
    Q = np.zeros(A.shape, dtype=np.int16)
    for i in layers:
        for j in layers:
            paths = np.zeros(len(A), dtype=np.uint8)
            for k in layers:
                paths |= plus[A[:, i, k], A[:, k, j]]
            S = paths & ~A[:, i, j] & (6 if i == j else 7)
            Q[:, i, j] = pc[A[:, i, j]] - pc[S]
    return Q

def certificates(A):
    L = np.zeros(A.shape, dtype=np.int16)
    for k in range(3):
        i, j = [a for a in range(3) if a != k]
        x, y = pc[A[:, i, j]], pc[A[:, j, i]]
        m = np.maximum(pc[A[:, i, i]], pc[A[:, j, j]])
        both = np.minimum(x, y) > m
        # In a tie both singleton proofs apply, so use their sum.
        L[:, k, i] = both | (x <= y)
        L[:, k, j] = both | (y <= x)
        sub = gap(A, [i, j])
        assert ((L[:, k:k+1, :] @ sub) <= 0).all()
    return L

def dual(D):
    # Find a nonzero c >= 0 with cD <= 0. A nonempty section sum(c)=1
    # is a compact polygon with a vertex, even if it is lower dimensional.
    # A vertex ray lies on two independent homogeneous constraint planes.
    D = D.astype(np.int32)
    n = len(D)
    C = np.concatenate((np.broadcast_to(-np.eye(3, dtype=np.int32),
                                         (n, 3, 3)), D.transpose(0, 2, 1)), axis=1)
    w = np.zeros((n, 3), dtype=np.int32)
    for i, j in combinations(range(6), 2):
        idx = np.flatnonzero(~w.any(axis=1))
        if not len(idx):
            break
        c = np.cross(C[idx, i], C[idx, j])
        c *= np.sign(c.sum(axis=1))[:, None]
        ok = (c.sum(axis=1) > 0) & ((C[idx] @ c[:, :, None]) <= 0).all(axis=(1, 2))
        w[idx[ok]] = c[ok]
    return w

reg = np.array([[[0,2,2],[2,0,2],[2,2,0]]], dtype=np.uint8)
assert np.array_equal(gap(reg, range(3))[0], -np.eye(3, dtype=int))
counts = dict(single=0, mixture_only=0, unrestricted_only=0, no_dual=0)
examples = {}
for start in range(0, N, 8192):
    ids = np.arange(start, min(start + 8192, N))
    A = offsets(ids)
    Q = gap(A, range(3))
    L = certificates(A)
    D = L @ Q
    single = (D <= 0).all(axis=2).any(axis=1)
    counts["single"] += int(single.sum())
    idx = np.flatnonzero(~single)
    if not len(idx):
        continue
    c = dual(D[idx])
    mix = c.any(axis=1)
    counts["mixture_only"] += int(mix.sum())
    if mix.any() and "mixture_only" not in examples:
        h = np.flatnonzero(mix)[0]
        u = idx[h]
        examples["mixture_only"] = (int(ids[u]), Q[u].tolist(), L[u].tolist(), c[h].tolist())
    idx = idx[~mix]
    if not len(idx):
        continue
    y = dual(Q[idx])
    ok = y.any(axis=1)
    counts["unrestricted_only"] += int(ok.sum())
    counts["no_dual"] += int((~ok).sum())
    for name, mask in [("unrestricted_only", ok), ("no_dual", ~ok)]:
        if mask.any() and name not in examples:
            h = np.flatnonzero(mask)[0]
            u = idx[h]
            examples[name] = (int(ids[u]), A[u].tolist(), Q[u].tolist(),
                              L[u].tolist(), y[h].tolist())
assert sum(counts.values()) == N
print("regression Q:", gap(reg, range(3))[0].tolist())
print("labelled assignments:", counts)
print("first examples:", examples)
```
