```python
from itertools import combinations, product
from math import comb
import numpy as np

N = 22

def longest(w):
    # Columns are words. L[i], R[i] start at the indicated endpoint
    # of [i,i+d], without requiring the opposite endpoint to be used.
    L = np.ones(w.shape, dtype=np.uint8)
    R = L.copy()
    bestL, bestR = L[-1].copy(), R[0].copy()
    successor = (w + 1) % 3
    for d in range(1, N):
        red = w[d:] != successor[:-d]
        L, R = (np.maximum(L[:-1], np.where(red, 1 + R[1:], 0)),
                np.maximum(R[1:], np.where(red, 1 + L[:-1], 0)))
        # Every left start i is covered by [i,N-1]; every right
        # start j is covered by [0,j]. Neither start is fixed globally.
        np.maximum(bestL, L[-1], out=bestL)
        np.maximum(bestR, R[0], out=bestR)
    return bestL, bestR

overall = None
total = survived = avoiding = 0
for r in range(1, 8):
    cuts = np.array(list(combinations(range(1, N), r-1)), dtype=np.intp)
    run = np.zeros((N, len(cuts)), dtype=np.uint8)
    if r > 1:
        run[cuts.T, np.arange(len(cuts))] = 1
    run = np.cumsum(run, axis=0, dtype=np.uint8)
    hist = np.zeros(N+1, dtype=np.int64)
    exemplar = None
    for steps in product((1, 2), repeat=r-1):
        letters = [0]
        for s in steps:
            letters.append((letters[-1] + s) % 3)
        words = np.array(letters, dtype=np.uint8)[run]
        keep = np.ones(len(cuts), dtype=bool)
        for c in range(3):
            keep &= (words == c).sum(axis=0, dtype=np.uint8) < 10
        idx = np.flatnonzero(keep)
        for k in range(0, len(idx), 4096):
            w = np.ascontiguousarray(words[:, idx[k:k+4096]])
            left, right = longest(w)
            score = np.maximum(left, right)
            hist += np.bincount(score, minlength=N+1)
            j = int(score.argmin())
            if exemplar is None or score[j] < exemplar[0]:
                exemplar = (int(score[j]), ''.join(map(str, w[:, j])),
                            int(left[j]), int(right[j]))
    size = comb(N-1, r-1) * 2**(r-1)
    total += size
    survived += int(hist.sum())
    avoiding += int(hist[:10].sum())
    if exemplar is not None and (overall is None or exemplar[0] < overall[0]):
        overall = exemplar
    print("runs", r, "total", size, "clique-pruned", size-int(hist.sum()),
          "survivor histogram", {i:int(x) for i,x in enumerate(hist) if x},
          "best (max,word,left,right)", exemplar, flush=True)

print("TOTAL", total, "SURVIVORS", survived, "AVOIDING", avoiding, flush=True)
if overall is not None:
    score, word, left, right = overall
    w = tuple(map(int, word))
    blue = [[False]*N for _ in range(N)]
    for i, j in combinations(range(N), 2):
        blue[i][j] = blue[j][i] = (w[j] - w[i]) % 3 == 1
    p = (0,9,1,8,2,7,3,6,4,5)
    orders = (p, tuple(9-x for x in p))
    edges = [tuple(zip(q, q[1:])) for q in orders]
    copies = [0, 0]
    first = [None, None]
    tested = 0
    for S in combinations(range(N), 10):
        tested += 1
        for h, e in enumerate(edges):
            if all(not blue[S[u]][S[v]] for u, v in e):
                copies[h] += 1
                if first[h] is None:
                    first[h] = tuple(S[t] for t in orders[h])
    triples = triangles = 0
    for i, j, k in combinations(range(N), 3):
        triples += 1
        triangles += blue[i][j] and blue[j][k] and blue[i][k]
    assert (tested, triples) == (646646, 1540)
    assert triangles == 0 and ((sum(copies) == 0) == (score < 10))
    print("DIRECT CHECK", overall, "ten-subsets", tested, "red copies", copies,
          "first red paths", first, "triples", triples, "blue triangles", triangles)
```
