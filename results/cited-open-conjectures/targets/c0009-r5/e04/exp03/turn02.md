```python
from itertools import combinations, product
import numpy as np

# The clique filter settled avoidance, but not the full-family minimum:
# a discarded word with a red 10-clique could still score 10.
# Use the known upper bound for each run count, and include ties.
N = 22
caps = {1: 22, 2: 11, 3: 13, 4: 13, 5: 12, 6: 11, 7: 12}
# For r=2, the upper bound is attained by 0^11 1^11.
example10 = None

for r, cap in caps.items():
    cuts = np.array(list(combinations(range(1, N), r-1)), dtype=np.intp)
    runs = np.zeros((N, len(cuts)), dtype=np.uint8)
    if r > 1:
        runs[cuts.T, np.arange(len(cuts))] = 1
    runs = runs.cumsum(axis=0, dtype=np.uint8)
    hist = np.zeros(N+1, dtype=np.int64)
    for steps in product((1, 2), repeat=r-1):
        letters = [0]
        for s in steps:
            letters.append((letters[-1] + s) % 3)
        words = np.array(letters, dtype=np.uint8)[runs]
        clique_lb = np.maximum.reduce([(words == c).sum(axis=0) for c in range(3)])
        idx = np.flatnonzero((clique_lb >= 10) & (clique_lb <= cap))
        for k in range(0, len(idx), 4096):
            w = np.ascontiguousarray(words[:, idx[k:k+4096]])
            succ = (w + 1) % 3
            L = np.ones_like(w)
            R = np.ones_like(w)
            best = L[0].copy()
            for d in range(1, N):
                red = w[d:] != succ[:-d]
                L, R = (np.maximum(L[:-1], np.where(red, 1 + R[1:], 0)),
                        np.maximum(R[1:], np.where(red, 1 + L[:-1], 0)))
                np.maximum(best, L[-1], out=best)
                np.maximum(best, R[0], out=best)
            hist += np.bincount(best, minlength=N+1)
            if example10 is None and np.any(best == 10):
                example10 = tuple(map(int, w[:, np.flatnonzero(best == 10)[0]]))
    assert not hist[:10].any()
    print("runs", r, "cap", cap, "additional counts through cap",
          {i: int(hist[i]) for i in range(10, cap+1) if hist[i]}, flush=True)

if example10 is not None:
    w = example10
    blue = [[False]*N for _ in range(N)]
    for i, j in combinations(range(N), 2):
        blue[i][j] = blue[j][i] = (w[j]-w[i]) % 3 == 1
    print("score-10 word", ''.join(map(str, w)))
    for k in (10, 11):
        p = tuple(t//2 if t % 2 == 0 else k-1-t//2 for t in range(k))
        orders = (p, tuple(k-1-x for x in p))
        edges = [tuple(zip(q, q[1:])) for q in orders]
        counts = [0, 0]
        tested = 0
        for S in combinations(range(N), k):
            tested += 1
            for h, e in enumerate(edges):
                counts[h] += all(not blue[S[u]][S[v]] for u, v in e)
        print("size", k, "subsets", tested, "red copies", counts)
        assert (sum(counts) > 0) == (k == 10)
    triangles = sum(blue[i][j] and blue[j][k] and blue[i][k]
                    for i, j, k in combinations(range(N), 3))
    assert triangles == 0
    print("blue triangles", triangles, "of 1540")
```
