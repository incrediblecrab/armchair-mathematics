```python
from functools import cache
from itertools import combinations, permutations
import numpy as np

P = np.array([(0,) + p for p in permutations(range(1, 8))], dtype=np.int8)
red = {3, 4, 5}
assert not any((a + b) % 8 in red for a in red for b in red)

def longest_all(words):
    x = words.T.copy()  # rows are ordered positions; columns are layouts
    # On [i,j], low counts additional vertices starting at i, choosing a
    # high vertex next. high starts at j and chooses a low vertex next.
    low = np.zeros_like(x)
    high = np.zeros_like(x)
    best = np.ones(x.shape[1], dtype=np.int8)
    for gap in range(1, len(x)):
        diff = (x[gap:] - x[:-gap]) & 7
        blue = (diff < 3) | (diff > 5)
        skip_j, skip_i = low[:-1], high[1:]
        low = np.maximum(skip_j, blue * (1 + skip_i))
        high = np.maximum(skip_i, blue * (1 + skip_j))
        # Last interval on this diagonal ends at N. Only start at its low end.
        best = np.maximum(best, 1 + low[-1])
    return best

def check_minimizer(word):
    n = len(word)
    def blue(i, j):
        return (word[j] - word[i]) % 8 not in red

    triangles = sum(not (blue(i, j) or blue(j, k) or blue(i, k))
                    for i, j, k in combinations(range(n), 3))
    assert triangles == 0

    # Independent recurrence: fix the first edge, then try every legal
    # next vertex strictly inside it. Retain a longest path as a witness.
    @cache
    def tail(i, j, move_low):
        if move_low:
            return max(((h,) + tail(h, j, False)
                        for h in range(i + 1, j) if blue(h, j)),
                       key=len, default=())
        return max(((h,) + tail(i, h, True)
                    for h in range(i + 1, j) if blue(i, h)),
                   key=len, default=())

    paths = [max(((i, j) + tail(i, j, True)
                  for j in range(i + 1, n) if blue(i, j)),
                 key=len, default=(i,)) for i in range(n)]
    path = max(paths, key=len)
    ordered = sorted(path)
    assert len(set(path)) == len(path)
    assert all(v == ordered[h // 2 if h % 2 == 0 else -1 - h // 2]
               for h, v in enumerate(path))
    assert all(blue(i, j) for i, j in zip(path, path[1:]))
    return triangles, [len(p) for p in paths], [v + 1 for v in path]

for t in (1, 2):
    rows = []
    for s in range(1, 8):
        offsets = np.tile(np.array([0, s, 0, s, 0], dtype=np.int8), t)
        words = ((P[:, :, None] + offsets) & 7).reshape(len(P), 40 * t)
        lengths = longest_all(words)
        idx = int(lengths.argmin())
        minimum = int(lengths[idx])
        count = int(np.count_nonzero(lengths == minimum))
        rows.append((minimum, s, count, P[idx].tolist(), words[idx].tolist()))
    minimum, s, _, pi, word = min(rows, key=lambda row: (row[0], row[1]))
    triangles, per_start, witness = check_minimizer(word)
    assert max(per_start) == len(witness) == minimum
    print(f"t={t} N={40*t} target={16*t+1} layouts={7*len(P)}")
    print("by s (s, minimum, number attaining it):",
          [(r[1], r[0], r[2]) for r in rows])
    print("global minimum:", minimum, "multiplicity:",
          sum(r[2] for r in rows if r[0] == minimum))
    print("minimizer s, pi:", s, pi)
    print("red triangles:", triangles, "exact longest lengths by starting vertex:", per_start)
    print("longest blue AP, 1-based positions in traversal order:", witness, flush=True)
```
