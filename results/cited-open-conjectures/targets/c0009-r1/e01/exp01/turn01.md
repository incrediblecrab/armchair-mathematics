```python
from itertools import combinations
import numpy as np

def masks(runs):
    return [m for m in range(1 << 12) if (m & ~(m << 1)).bit_count() <= runs]

def offsets(m, first):
    return [first + k for k in range(12) if (m >> k) & 1]

def search(runs):
    ms = masks(runs)
    assert len(ms) == {1: 79, 2: 794}[runs]
    # Each byte is the set of blue neighbors in B of one A or C vertex.
    A = np.array([[sum(((m >> (y-x+6)) & 1) << y for y in range(6))
                   for m in ms] for x in range(7)], dtype=np.uint8)
    C = np.array([[sum(((m >> (z-y+5)) & 1) << y for y in range(6))
                   for m in ms] for z in range(7)], dtype=np.uint8)
    hist = np.zeros(21, dtype=np.int64)
    best = 21
    for start in range(0, len(ms), 16):
        a = A[:, start:start+16, None]
        c = C[:, None, :]
        low = np.ones((20, a.shape[1], len(ms)), dtype=np.uint8)
        high = low.copy()
        for d in range(1, 20):
            for i in range(20-d):
                j = i+d
                if i < 7 <= j < 13:
                    red = (a[i] & (1 << (j-7))) == 0
                elif 7 <= i < 13 <= j:
                    red = (c[j-13] & (1 << (i-7))) == 0
                elif i < 7 and j >= 13:
                    red = (a[i] & c[j-13]) != 0
                else:
                    red = True
                # Both extensions must read states from strictly smaller spans.
                new_low, new_high = high[j]+1, low[i]+1
                np.maximum(low[i], new_low, out=low[i], where=red)
                np.maximum(high[j], new_high, out=high[j], where=red)
        score = np.maximum(low.max(axis=0), high.max(axis=0))
        hist += np.bincount(score.ravel(), minlength=21)
        if int(score.min()) < best:
            u, v = np.unravel_index(score.argmin(), score.shape)
            best = int(score[u, v])
            sample = (ms[start+u], ms[v], low[:, u, v].tolist(), high[:, u, v].tolist())
    assert hist.sum() == len(ms)**2
    print("interval limit", runs, "tested", int(hist.sum()),
          "histogram of longest reflective red path",
          {i: int(n) for i, n in enumerate(hist) if n})
    return best, sample

def verify(sample):
    sm, tm, low, high = sample
    S, T = set(offsets(sm, -6)), set(offsets(tm, -5))
    def red(i, j):
        if i > j:
            i, j = j, i
        if i < 7 <= j < 13:
            return j-7-i not in S
        if 7 <= i < 13 <= j:
            return (j-13)-(i-7) not in T
        if i < 7 and j >= 13:
            return any(y-i in S and j-13-y in T for y in range(6))
        return True
    R = [[red(i, j) for j in range(20)] for i in range(20)]
    triangles = sum(not (R[i][j] or R[i][k] or R[j][k])
                    for i, j, k in combinations(range(20), 3))
    print("minimizer S =", sorted(S), "T =", sorted(T))
    print("low =", low, "high =", high, "blue triangles =", triangles)
    assert triangles == 0
    for k in (8, 9):
        order = [t//2 if t % 2 == 0 else k-1-t//2 for t in range(k)]
        counts = []
        for p in (order, [k-1-r for r in order]):
            edges = list(zip(p, p[1:]))
            counts.append(sum(all(R[X[i]][X[j]] for i, j in edges)
                              for X in combinations(range(20), k)))
        print("direct counts, order", k, "(identity, reflection):", counts)
        assert [n > 0 for n in counts] == [max(low) >= k, max(high) >= k]

for runs in (1, 2):
    best, sample = search(runs)
    verify(sample)
    if best <= 8:
        break
```
