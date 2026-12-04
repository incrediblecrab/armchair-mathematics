```python
import numpy as np
from itertools import combinations

E = list(combinations(range(5), 2))
D = np.array([[int(v in e) for v in range(5)] for e in E], dtype=np.int64)
rng = np.random.default_rng(81471)

def correction(d, t, q):
    return (-(1-t)*d - t*np.roll(d, 1, axis=-1)) % q

def avoiding4(t):
    # All edge tables of masses 15..20 avoiding every length-20 witness.
    prev = np.array([0], dtype=np.int64)
    shifts = 5*np.arange(10, dtype=np.int64)
    out = {}
    for n in range(1, 21):
        parts = []
        for i in range(10):
            a = prev[:prev.searchsorted(1 << (5*(i+1)))] + (1 << (5*i))
            if n > 4:
                for h in range(i):
                    idx = np.flatnonzero((a >> (5*h)) & 31)
                    sub = a[idx] - (1 << (5*h))
                    p = prev.searchsorted(sub)
                    valid = p < len(prev)
                    valid[valid] = prev[p[valid]] == sub[valid]
                    keep = np.ones(len(a), dtype=bool)
                    keep[idx[~valid]] = False
                    a = a[keep]
            if n % 4 == 0:
                x = (a[:, None] >> shifts) & 31
                a = a[n + correction(x @ D, t, 4).sum(axis=1) != 20]
            parts.append(a)
        prev = np.sort(np.concatenate(parts))
        if n >= 15:
            out[n] = (prev[:, None] >> shifts) & 31
    return out

def exhaustive8(c, t):
    # The fifth residue is forced by the length and the first four degrees.
    reach = np.zeros((41, 8, 8, 8, 8), dtype=bool)
    reach[0, 0, 0, 0, 0] = True
    for v, inc in zip(c, D):
        for _ in range(int(v)):
            reach[1:] |= np.roll(reach[:-1], tuple(inc[:4]), axis=(1,2,3,4))
    for j in range(1, 6):
        a = np.argwhere(reach[8*j])
        d = np.column_stack((a, (-a.sum(axis=1)) % 8))
        if np.any(correction(d, t, 8).sum(axis=1) == 8*(5-j)):
            return True
    return False

# If floor(c/2) contains a q=4 witness, doubling both its edge counts
# and its basis counts is a q=8 witness. Check all remaining lifts at mass 40.
for t in (0, 2, 4, 6):
    small = avoiding4(t % 4)
    orders = [rng.permutation(10) for _ in range(48)]
    tested = fast = slow = 0
    survivors = []
    by_mass = []
    for m, rows in small.items():
        odd = 40 - 2*m
        lifts = 0
        for I in combinations(range(10), odd):
            c = 2*rows
            c[:, list(I)] += 1
            lifts += len(c)
            for order in orders:
                if not len(c):
                    break
                a = c[:, order]
                before = np.cumsum(a, axis=1) - a
                hit = np.zeros(len(a), dtype=bool)
                for j in (3, 2, 4, 1, 5):
                    x = np.minimum(a, np.maximum(0, 8*j-before))
                    d = x @ D[order]
                    hit |= correction(d, t, 8).sum(axis=1) == 8*(5-j)
                fast += int(hit.sum())
                c = c[~hit]
            for row in c:
                slow += 1
                if not exhaustive8(row, t):
                    survivors.append(row.tolist())
        tested += lifts
        by_mass.append((m, len(rows), lifts))
    assert fast + slow == tested
    print("q=8 t=", t, "(halved mass, avoiding q=4 tables, lifts):", by_mass,
          "greedy certified:", fast, "exact DP checked:", slow,
          "survivors:", survivors[:10], "total survivors:", len(survivors), flush=True)
```
