```python
from itertools import combinations
import numpy as np

def interval_test(n):
    I = np.arange(n)
    bar = 2*n - 1
    sets = [s for k in range(4) for s in combinations(range(n), k)]
    triples = np.array([s + (n,)*(3-len(s)) for s in sets])
    a, b, c = triples.T
    masks = np.array([sum(1 << i for i in s) for s in sets])
    idx = np.full(1 << n, -1, dtype=int)
    idx[masks] = np.arange(len(sets))
    mask = np.repeat(masks, n)
    p = np.tile(I, len(sets))
    F = len(p)
    rows = np.arange(F)
    letters = np.where((mask[:, None] >> I) & 1, bar-I, I)
    mark = letters[rows, p]
    L = ((n-1)*(n-2)//2 + ((letters >= n)*(n-I)).sum(1)
         + (letters < mark[:, None]).sum(1))
    bigger = np.where(letters > mark[:, None], letters, 2*n)
    succ = np.where(bigger.min(1) < 2*n, n*(rows//n)+bigger.argmin(1), F)

    labels = [(i,i,-1) for i in I] + [(i,j,s) for i,j in combinations(I,2) for s in (1,-1)]
    A = np.empty((F, n*n), dtype=np.int32)
    for k,(i,j,s) in enumerate(labels):
        if i == j:
            newmask = mask ^ (1 << i)
        else:
            change = (((mask >> i) ^ (mask >> j)) & 1) ^ int(s == -1)
            newmask = mask ^ (change*((1 << i) | (1 << j)))
        newblock = idx[newmask]
        newp = np.where(p == i, j, np.where(p == j, i, p))
        A[:,k] = np.where(newblock < 0, F, n*newblock + newp)

    totals = np.zeros((2,4), dtype=np.int64)
    for top in combinations(range(n), 3):
        partok = np.repeat((triples >= top).all(1), n)
        block = idx[sum(1 << i for i in top)]
        for h,j in enumerate(top[1:]):
            w = n*block + j
            inside = partok & (mark <= mark[w])
            degree = np.r_[inside, False][A].sum(1)
            q = degree - L[w]
            assert q[w] == 0 and (q[inside] >= 0).all()

            # For each sign set, find the largest positive-defect mark below U.
            # Prefix maxima over its three indices then test the ENTIRE upper
            # interval of each X, without assuming the ordinary Lookup Theorem.
            grid = np.full((n+1,)*3, -1, dtype=int)
            grid[a,b,c] = np.where(inside & (q > 0), mark, -1).reshape(-1,n).max(1)
            for axis in range(3):
                np.maximum.accumulate(grid, axis=axis, out=grid)
            need = inside & (q == 0) & (mark <= np.repeat(grid[a,b,c], n))
            v = succ[need]
            sq = np.r_[np.where(inside, q, -1), -1][v]
            totals[h] += (1, inside.sum(), len(v), (sq == 1).sum())
            if (sq != 1).any():
                x = np.flatnonzero(need)[np.flatnonzero(sq != 1)[0]]
                z = np.flatnonzero(inside & (q > 0) & (mark >= mark[x])
                                   & np.repeat((triples <= triples[x//n]).all(1), n))[0]
                print("successor rule failure (zero-based indices)", n, top, j,
                      "X", sets[x//n], p[x], "Z", sets[z//n], p[z],
                      "length, degrees X,Z", L[w], degree[x], degree[z], flush=True)
                raise AssertionError("examine other visible neighbors")
    print(n, "[-b,-c]: tops, pairs, zero with positive anywhere above, successor defect one:",
          totals.tolist(), flush=True)
    return totals

grand = np.zeros((2,4), dtype=np.int64)
for n in range(3,15):
    grand += interval_test(n)
print("grand totals", grand.tolist())
```
