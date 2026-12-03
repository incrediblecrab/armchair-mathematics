```python
from itertools import permutations, product, combinations
from functools import lru_cache
import numpy as np

perms = np.array([(0,) + p for p in permutations(range(1, 8))], dtype=np.int16)
transforms = list(product(range(8), (-1, 1)))
t, s = np.array(transforms, dtype=np.int16).T
red = {1, 4, 7}
blue_diff = np.array([d not in red for d in range(8)])

def longest_batch(w):
    # w[position, word]. At width d, row[i] maximizes lengths starting
    # i -> h for i < h <= i+d; col[i] does so for i+d -> h, i <= h < i+d.
    # A singleton of length 1 is always available.
    n, batch = w.shape
    row = np.ones((n, batch), dtype=np.uint8)
    col = row.copy()
    best = row[0].copy()
    for d in range(1, n):
        blue = blue_diff[(w[d:] - w[:-d]) & 7]
        row, col = (np.maximum(row[:-1], blue * (1 + col[1:])),
                    np.maximum(col[1:], blue * (1 + row[:-1])))
        # This row now reaches the last vertex. Only count left starts.
        np.maximum(best, row[-1], out=best)
    return best

def verify(w):
    n = len(w)
    def blue(i, j):
        return (w[j] - w[i]) % 8 not in red

    @lru_cache(None)
    def tail(i, j, at_high):
        last = j if at_high else i
        return max(((m,) + (tail(m, j, False) if at_high else tail(i, m, True))
                    for m in range(i + 1, j) if blue(last, m)),
                   key=len, default=())

    path = max(((i, j) + tail(i, j, True)
                for i, j in combinations(range(n), 2) if blue(i, j)),
               key=len, default=(0,))
    v = sorted(path)
    assert len(set(v)) == len(v)
    assert list(path) == [v[h//2] if h % 2 == 0 else v[-1-h//2]
                          for h in range(len(v))]
    assert all(blue(i, j) for i, j in zip(path, path[1:]))
    triangles = sum(not (blue(i, j) or blue(j, k) or blue(i, k))
                    for i, j, k in combinations(range(n), 3))
    return triangles, tuple(i + 1 for i in path)

total = 0
for a in (3, 5, 7):
    scores = np.empty((len(perms), len(transforms)), dtype=np.uint8)
    for start in range(0, len(perms), 64):
        chunk = perms[start:start + 64]
        p = np.repeat(chunk, len(transforms), axis=0)
        q = (np.tile(t, len(chunk))[:, None] +
             np.tile(s, len(chunk))[:, None] * p) % 8
        w = np.concatenate((np.repeat(p, a, axis=1),
                            np.repeat(q, 10 - a, axis=1)), axis=1)
        scores[start:start + len(chunk)] = longest_batch(
            np.ascontiguousarray(w.T, dtype=np.uint8)).reshape(len(chunk), -1)

    i, j = np.unravel_index(scores.argmin(), scores.shape)
    p = tuple(map(int, perms[i]))
    tj, sj = transforms[j]
    q = tuple((tj + sj*x) % 8 for x in p)
    word = [x for x in p for _ in range(a)] + [x for x in q for _ in range(10-a)]
    triangles, path = verify(word)
    minimum = int(scores[i, j])
    assert triangles == 0 and len(path) == minimum
    values, counts = np.unique(scores, return_counts=True)
    total += scores.size
    print(f"a={a} tested={scores.size} min={minimum} at_most_32={int((scores <= 32).sum())}")
    print("histogram:", dict(zip(map(int, values), map(int, counts))))
    print(f"minimizer p={p} t={tj} s={sj} q={q} red_triangles={triangles}")
    print("maximum blue AP in traversal order (1-based):", path, flush=True)

assert total == 241920
print("total tested:", total)
```
