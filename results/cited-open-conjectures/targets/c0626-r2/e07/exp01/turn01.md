```python
import itertools
from collections import Counter
import numpy as np

rng = np.random.default_rng(470705)
I = np.arange(15)
B = (((np.arange(16384)[:, None] << 1) >> I) & 1).astype(np.int16)
six = np.array(list(itertools.combinations(range(15), 6)), dtype=np.int16)
sm = (1 << six.astype(np.int32)).sum(1)
pc = np.array([i.bit_count() % 5 for i in range(32768)], dtype=np.int8)
digits = ((np.arange(78125)[:, None] // (5 ** np.arange(7))) % 5).astype(np.int16)
C4 = np.array([1, 4, 6, 4, 1], dtype=np.int64)
profiles = [(i, i) for i in range(15)] + list(itertools.combinations(range(15), 2))

def reduce_rows(rows):
    a = np.vstack((np.ones(15, dtype=np.int16), B[rows])).copy()
    piv = []
    for c in range(15):
        k = len(piv)
        nz = np.flatnonzero(a[k:, c])
        if not len(nz):
            continue
        j = k + nz[0]
        a[[k, j]] = a[[j, k]]
        a[k] = (a[k] * pow(int(a[k, c]), -1, 5)) % 5
        col = a[:, c].copy()
        col[k] = 0
        a = (a - col[:, None] * a[k]) % 5
        piv.append(c)
        if len(piv) == 8:
            return a, piv
    return None

def valid(rows):
    return (len(np.unique((1 << np.arange(7)) @ B[rows])) == 15
            and reduce_rows(rows) is not None)

def fresh():
    while True:
        t = int(rng.integers(4))
        r = rng.integers(16384, size=7)
        r[:t] = 1 << np.arange(t)
        if valid(r):
            return r

def collision(rows):
    hashes = (5 ** np.arange(7)) @ pc[(rows[:, None] << 1) & sm]
    order = np.argsort(hashes, kind="stable")
    h = hashes[order]
    for j in np.flatnonzero(h[1:] == h[:-1]) + 1:
        k = j - 1
        while k >= 0 and h[k] == h[j]:
            a, b = order[k], order[j]
            if not (sm[a] & sm[b]):
                w = np.zeros(15, dtype=np.int16)
                w[six[a]], w[six[b]] = 1, -1
                return w
            k -= 1
    return None

def kernel30(rows):
    a, piv = reduce_rows(rows)
    free = sorted(set(range(15)) - set(piv))
    v = np.empty((78125, 15), dtype=np.int16)
    v[:, free] = digits
    v[:, piv] = (-digits @ a[:, free].T) % 5
    v = v[v.sum(axis=1) == 30]
    assert np.all((v @ B[rows].T) % 5 == 0)
    return v

def indexed(v):
    w = C4[v].prod(axis=1)
    left = (4 - v).astype(np.int64)
    gram = left.T @ (w[:, None] * left)
    single = (w[:, None] * left * (left - 1)).sum(axis=0)
    return [int(single[i] // 12 if i == j else gram[i, j] // 16)
            for i, j in profiles]

for split in [False, True]:
    cap = np.array(([3, 3] + [4]*13) if split else ([2] + [4]*14))
    steps = 400
    cuts = np.empty((steps, len(B)), dtype=bool)
    stats = Counter()
    best = None
    r = fresh()
    for step in range(steps):
        w = collision(r)
        if w is None or step == 0:
            v = kernel30(r)
            counts = indexed(v)
            idx = int(np.argmin(counts))
            item = (counts[idx], profiles[idx], tuple(map(int, r << 1)), len(v))
            if best is None or item < best:
                best = item
            if counts[idx] == 0:
                i, j = profiles[idx]
                m = np.full(15, 4)
                m[i] -= 1
                m[j] -= 1
                assert not np.any(np.all(v <= m, axis=1))
                print("SURVIVOR: row masks, column capacities, N30:",
                      list(r << 1), m.tolist(), 0, flush=True)
                break
        if w is None:
            stats["collision_free"] += 1
            feasible = v[np.all(v <= cap, axis=1)]
            w = feasible[rng.integers(len(feasible))]
        else:
            stats["disjoint_collision"] += 1
        cuts[step] = ((B @ w) % 5 != 0)
        assert not cuts[step, r].any()
        allcuts = cuts[:step+1]
        for j in rng.permutation(7):
            fixed = np.delete(r, j)
            pending = ~allcuts[:, fixed].any(axis=1)
            possible = np.flatnonzero(allcuts[pending].all(axis=0))
            success = False
            for y in rng.permutation(possible)[:64]:
                trial = r.copy()
                trial[j] = y
                if valid(trial):
                    r = trial
                    success = True
                    break
            if success:
                break
        else:
            stats["resynthesized"] += 1
            while True:
                r = fresh()
                if allcuts[:, r].any(axis=1).all():
                    break
    print("target:", cap.tolist(), "candidates:", dict(stats),
          "minimum indexed N30 among fully counted supports/all 120 placements,",
          "deficit pair (zero based), normalized row masks (bit i = column i),",
          "unrestricted length-30 kernel vectors:", best, flush=True)
```
