```python
import numpy as np
from itertools import product

def deficits(n, total):
    if n == 0:
        if total == 0:
            yield ()
        return
    for x in range(max(0, total - 4*(n-1)), min(4, total) + 1):
        for tail in deficits(n-1, total-x):
            yield (x,) + tail

def indexed_N30(V, m):
    # Columns 1 and 2 of V are always (1,1) and (1,2).
    # Leave free coordinate 9 for the all-ones basis row.
    H = np.zeros((7, 10), dtype=int)
    for row, i in enumerate((0, 3, 4, 5, 6, 7, 8)):
        x, t = V[:, i]
        H[row, [i, 1, 2]] = (1, (t-2*x) % 5, (x-t) % 5)
    assert not np.any(V @ np.vstack((np.ones(10, dtype=int), H)).T % 5)
    assert sum(m) == 58
    # Multiply one factor per indexed term. Every coefficient is <= 2^58.
    dp = np.zeros((31,) + (5,)*7, dtype=np.uint64)
    dp[(0,)*8] = 1
    for g, copies in zip(H.T, m):
        for _ in range(copies):
            dp[1:] += np.roll(dp[:-1], tuple(map(int, g)), axis=tuple(range(1, 8)))
    return int(dp[(30,) + (0,)*7])

base = np.array(list(product((1, 2), range(5))), dtype=int).T
Y = np.array(list(product(range(5), repeat=2)), dtype=int)
bits = 1 << np.arange(10)
masks = np.arange(1024)
pop = np.array([i.bit_count() for i in range(1024)])

for A in (4, 5):
    B = 4 - np.array(list(deficits(10, 5*A + 40 - 58)), dtype=int)
    supports = masks[(pop > 0) & (pop <= A)]
    subset = (masks[:, None] & supports[None, :]) == masks[:, None]
    for d in ((0, 0), (0, 1), (2, 1)):
        V = base.copy()
        V[:, 0] = (V[:, 0] + d) % 5
        V[:, 5] = (V[:, 5] - d) % 5
        U = Y @ V % 5
        assert len(set(map(tuple, U))) == 25
        assert np.all(U.sum(axis=1) % 5 == 0)

        hits = np.zeros((len(B), len(supports)), dtype=np.uint8)
        for u in U:
            w = int(u.sum()) // 5
            if w <= 6 <= w + A:
                J = (u > B) @ bits
                eligible = subset & (pop <= w + A - 6)[:, None]
                hits += eligible[J]

        # Independently check a hole if one exists, otherwise a profile
        # attaining the minimum number of feasible residue words.
        r, s = np.unravel_index(hits.argmin(), hits.shape)
        a = ((supports[s] & bits) != 0).astype(int)
        a[np.flatnonzero(a)[0]] += A - a.sum()
        m = (5*a + B[r]).tolist()
        N = indexed_N30(V, m)
        minimum = int(hits[r, s])
        assert (N > 0) == (minimum > 0)
        excluded = int(np.count_nonzero(hits))
        print(f"d={d} A={A} excluded={excluded}/{hits.size} "
              f"holes={hits.size-excluded} min_feasible_words={minimum} "
              f"profiles_at_min={np.count_nonzero(hits == minimum)} "
              f"sample_m={m} indexed_N30={N}", flush=True)
```
