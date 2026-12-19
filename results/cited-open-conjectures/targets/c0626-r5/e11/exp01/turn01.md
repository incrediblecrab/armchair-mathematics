```python
import itertools as it
import math
import numpy as np

def digits(r):
    return (np.arange(3**r)[:, None] // (3**np.arange(r)) % 3).astype(np.int16)

X = digits(6)
W = ((-X @ X.T) % 3).astype(np.uint8)
weight = X.sum(axis=1).astype(np.uint8)
G = digits(7)
powers = 3**np.arange(7)
neg = ((-G) % 3) @ powers

def test_parent(h):
    # h encodes the thirteen columns, least significant trit first.
    terms = [v for v in h for _ in range(2)]
    def dp(seq):
        f = np.zeros((16, len(G)), dtype=np.int64)
        f[0, 0] = 1
        for v in seq:
            src = ((G - G[v]) % 3) @ powers
            f[1:] = f[1:] + f[:-1][:, src]
        assert int(f[15].sum()) == math.comb(len(seq), 15)
        return f
    f = dp(terms)
    assert f[14, 0] == f[15, 0] == 0
    A = np.flatnonzero((f[13, neg] == 0) & (f[14, neg] == 0))
    A = A[A != 0]
    count = 0
    for i, a in enumerate(A):
        bs = A[i+1:]
        t = ((-G[a] - G[bs]) % 3) @ powers
        for b in bs[(f[12, t] == 0) & (f[13, t] == 0)]:
            if count == 0:
                value = int(dp(terms + [0, a, b])[15, 0])
                assert value == 0
                print("HIT: indexed terms, F(15,0):", list(map(int, terms+[0,a,b])), value)
            count += 1
    print("H =", h, " |A| =", len(A), " surviving unordered pairs =", count)

total = 0
# Classify by active kernel coordinates. On m=6+r active coordinates
# the compact check is [I_r | B]; append 7-r independent unit columns.
for r in range(4):
    q = 3**r
    Q = digits(r)
    p = 3**np.arange(r)
    units = tuple(map(int, p))
    if r:
        maps = []
        for basis in it.permutations(range(1, q), r):
            perm = ((Q @ Q[list(basis)]) % 3) @ p
            if len(set(perm)) == q:
                maps.append(perm)
        maps = np.array(maps, dtype=np.uint8)
    else:
        maps = np.zeros((1, 1), dtype=np.uint8)
    keypowers = q**np.arange(6+r, dtype=np.int64)
    known, reps = set(), []
    choices = it.combinations_with_replacement(range(q), 6)
    while batch := list(it.islice(choices, 2048)):
        bs = np.array(batch, dtype=np.int16)
        rows = (Q[bs].transpose(0, 2, 1) @ (3**np.arange(6)))
        active = (rows != 0).all(axis=1)
        bs, rows = bs[active], rows[active]
        if not len(bs):
            continue
        w = np.broadcast_to(weight, (len(bs), len(X))).copy()
        for j in range(r):
            w += W[rows[:, j]]
        ok = ~((w == 14) | (w == 15)).any(axis=1)
        for b in bs[ok]:
            compact = np.sort(np.array((*units, *b), dtype=int))
            key = int(compact @ keypowers)
            if key in known:
                continue
            orbit = np.sort(maps[:, compact], axis=1)
            keys = orbit @ keypowers
            known.update(map(int, np.unique(keys)))
            reps.append(tuple(map(int, orbit[np.argmin(keys)])))
    print("active coordinates =", 6+r, "inequivalent parents =", len(reps), flush=True)
    for rep in sorted(reps):
        test_parent(rep + tuple(3**i for i in range(r, 7)))
    total += len(reps)
print("Distinct reported classes recovered:", total, "of 22")
```
