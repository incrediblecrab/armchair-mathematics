```python
from collections import Counter
import numpy as np

L = {0, 1, 3}
Z = set(range(7))
ALL = (1 << 28) - 1
LOW = sum(1 << (7*r) for r in range(4))
HIGH = LOW << 6
odd = [x for x in range(128) if x.bit_count() <= 2]

def histogram(a):
    rows = (Z, L, Z - {0}, {(a-x) % 7 for x in L})
    # Bit 7*i+j denotes the actual translate D+(i,j).
    T = []
    for r in range(4):
        point = [
            sum(1 << (7*i+j) for i in range(4) for j in range(7)
                if (x-j) % 7 in rows[(r-i) % 4])
            for x in range(7)
        ]
        tab = [ALL]
        for s in range(1, 128):
            b = s & -s
            tab.append(tab[s ^ b] & point[b.bit_length()-1])
        T.append(tab)
    E = Counter(x & y for x in T[0] for y in T[2])
    O = Counter(T[1][x] & T[3][y] for x in odd for y in odd)
    assert sum(E.values()) == 16384 and sum(O.values()) == 841
    em = np.fromiter(E, dtype=np.uint32)
    ew = np.fromiter(E.values(), dtype=np.int64)
    H = Counter()
    for om, ow in O.items():
        keys, inv = np.unique(em & om, return_inverse=True)
        counts = np.zeros(len(keys), dtype=np.int64)
        np.add.at(counts, inv, ew)
        H.update(dict(zip(map(int, keys), map(int, counts * ow))))
    assert sum(H.values()) == 16384 * 841
    H.pop(0, None)
    return E, O, H

def orbit(p):
    for _ in range(7):
        yield p
        yield ((p >> 14) | (p << 14)) & ALL
        p = ((p & ~HIGH) << 1) | ((p & HIGH) >> 6)

for a in range(7):
    E, O, H = histogram(a)
    M = np.fromiter(H, dtype=np.uint32)
    W = np.fromiter(H.values(), dtype=np.int64)
    K = np.fromiter((p.bit_count() for p in H), dtype=np.int8)
    principal = [int(W[(M & (1 << j)) != 0].sum()) for j in range(28)]
    assert max(principal) == 8192 * 7**2
    print("a", a, "even/odd/joint mask counts", len(E), len(O), len(H),
          "witnessed holes", int(W.sum()), "principal weights", sorted(set(principal)),
          flush=True)
    stats = []
    for k in sorted(set(map(int, K))):
        mk, wk = M[K >= k], W[K >= k]
        remaining = set(map(int, M[K == k]))
        peak = above_principal = above_target = 0
        while remaining:
            p = next(iter(remaining))
            remaining.difference_update(orbit(p))
            # Only the anchor is normalized, never the family.
            pool = int(wk[(mk & p) != 0].sum())
            peak = max(peak, pool)
            above_principal += pool > max(principal)
            above_target += pool > 524288
        stats.append((k, peak, above_principal, above_target))
    print("(minimum witness count, largest anchor pool, #orbits >401408, #orbits >524288)",
          stats, flush=True)
```
