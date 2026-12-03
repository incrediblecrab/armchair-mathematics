```python
from itertools import permutations, combinations
from functools import cache
import numpy as np

# Translate the first label to 0, then choose one of the two reflections.
P = np.array([(0,) + p for p in permutations(range(1, 8))
              if p < tuple((-x) % 8 for x in p)], dtype=np.uint8)
assert P.shape == (2520, 8)
blue = np.array([d not in (1, 4, 7) for d in range(8)])
assert not any(all(not blue[(x-y) % 8] for x, y in combinations(s, 2))
               for s in combinations(range(8), 3))

def longest(W):
    # W[position, permutation]. Process i decreasing and j increasing.
    n, batch = W.shape
    col = np.ones((n, batch), dtype=np.uint8)
    ans = np.ones(batch, dtype=np.uint8)
    for i in reversed(range(n-1)):
        row = np.ones(batch, dtype=np.uint8)
        for j in range(i+1, n):
            mask = blue[(W[j] - W[i]) & 7]
            # col[j]: best j->k with i<k<j; row: best i->k with i<k<j.
            forward = col[j] + 1
            backward = row + 1
            np.maximum(col[j], backward, out=col[j], where=mask)
            np.maximum(row, forward, out=row, where=mask)
        np.maximum(ans, row, out=ans)  # Only left-to-right starts.
    return ans

def certify(w, m, ell):
    # Independently count paths of specified lengths on the minimizing word.
    n = len(w)
    def red(i, j):
        return (w[i] - w[j]) % 8 in (1, 4, 7)
    triangles = sum(red(i,j) and red(i,k) and red(j,k)
                    for i,j,k in combinations(range(n), 3))
    @cache
    def paths(i, j, length):
        if abs(i-j)+1 < length or red(i,j):
            return 0
        if length == 2:
            return 1
        return sum(paths(j,k,length-1)
                   for k in range(min(i,j)+1, max(i,j)))
    counts = {s: sum(paths(i,j,s) for i,j in combinations(range(n), 2))
              for s in sorted({ell, m, m+1})}
    assert triangles == 0 and counts[m] > 0 and counts[m+1] == 0
    return triangles, counts

for t, ell in [(3, 10), (4, 13), (5, 17)]:
    for phase in (0, 1):  # Phase 0 starts with one copy; also check the opposite phase.
        slots = np.arange(8)
        first = np.where(slots % 2 == phase, 1, t-1)
        hist = np.zeros(8*t+1, dtype=np.int64)
        best = 8*t+1
        for a in (1, 3, 5, 7):
            for b in range(8):
                second = (a*slots+b) % 8
                order = np.r_[np.repeat(slots, first),
                              np.repeat(second, t-first[second])]
                W = np.ascontiguousarray(P[:, order].T)
                lengths = longest(W)
                hist += np.bincount(lengths, minlength=len(hist))
                idx = int(lengths.argmin())
                if int(lengths[idx]) < best:
                    best = int(lengths[idx])
                    example = (P[idx].tolist(), a, b, W[:,idx].tolist())
        assert hist.sum() == 80640
        pi, a, b, w = example
        triangles, counts = certify(w, best, ell)
        print(f"t={t} ell={ell} phase={phase} tested={hist.sum()} "
              f"qualifying={hist[:ell].sum()} minimum={best} minimizers={hist[best]}",
              f"pi={pi} a={a} b={b} word={''.join(map(str,w))}",
              f"red_triangles={triangles} exact_blue_AP_counts={counts}",
              sep="\n", flush=True)
```
