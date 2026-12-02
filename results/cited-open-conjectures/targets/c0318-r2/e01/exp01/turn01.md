```python
from functools import cache
from itertools import combinations
from math import comb

import numpy as np
from scipy.sparse import csr_matrix, vstack
from scipy.sparse.csgraph import maximum_bipartite_matching

def catalan(k):
    return comb(2 * k, k) // (k + 1)

def crosses(p, q):
    a, b = p
    c, d = q
    return a < c < b < d or c < a < d < b

def sweep(n):
    chords = [(i, j) for i in range(n) for j in range(i + 2, n)
              if (i, j) != (0, n - 1)]
    bit = {c: 1 << k for k, c in enumerate(chords)}

    @cache
    def triangulate(i, j):
        if j == i + 1:
            return (0,)
        root = bit.get((i, j), 0)
        return tuple(root | left | right for k in range(i + 1, j)
                     for left in triangulate(i, k) for right in triangulate(k, j))

    masks = sorted(triangulate(0, n - 1))
    assert len(set(masks)) == len(masks) == catalan(n - 2)
    assert all(t.bit_count() == n - 3 for t in masks)
    for p, q in combinations(chords, 2):
        if crosses(p, q):
            pq = bit[p] | bit[q]
            assert not any(t & pq == pq for t in masks)

    e = (1, n - 1)
    S = np.array([t for t in masks if t & bit[e]], dtype=np.uint64)
    O = np.array([t for t in masks if not t & bit[e]], dtype=np.uint64)
    assert len(S) == catalan(n - 3)
    conflict = vstack([
        csr_matrix((O[i:i+128, None] & S[None, :]) == 0)
        for i in range(0, len(O), 128)
    ], format="csr")

    def length(c):
        d = c[1] - c[0]
        return min(d, n - d)

    ears = [c for c in chords if length(c) == 2 and c != e]
    thirds = [c for c in chords if length(c) == 3]
    present = {c: (O & np.uint64(bit[c])) != 0 for c in ears + thirds}
    sizes, gains, full_slacks = [], [], []
    best = None
    for a, b in combinations(ears, 2):
        if crosses(a, b):
            continue
        for c in thirds:
            if crosses(a, c) or crosses(b, c):
                continue
            A, B, C = present[a], present[b], present[c]
            rows = np.flatnonzero((A & B) | (A & C) | (B & C))
            G = conflict[rows]
            mate = maximum_bipartite_matching(G, perm_type="column")
            assert len(mate) == len(rows)
            matched = mate >= 0
            nu = int(matched.sum())
            assert len(np.unique(mate[matched])) == nu
            assert np.all((O[rows[matched]] & S[mate[matched]]) == 0)
            gain = len(rows) - nu
            sizes.append(len(rows))
            gains.append(gain)
            full_slack = np.count_nonzero(np.bincount(G.indices)) - len(rows)
            full_slacks.append((int(full_slack), (a, b, c), len(rows)))

            if gain and (best is None or gain > best[0]):
                inverse = np.full(len(S), -1, dtype=int)
                inverse[mate[matched]] = np.flatnonzero(matched)
                X = ~matched
                N = np.zeros(len(S), dtype=bool)
                frontier = np.flatnonzero(X)
                while len(frontier):
                    neighbors = np.unique(G[frontier].indices)
                    new = neighbors[~N[neighbors]]
                    N[new] = True
                    assert np.all(inverse[new] >= 0)
                    reached = inverse[new]
                    frontier = reached[~X[reached]]
                    X[frontier] = True
                xm = O[rows[X]]
                exact_N = np.zeros(len(S), dtype=bool)
                for u in xm:
                    exact_N |= (S & u) == 0
                assert np.array_equal(exact_N, N)
                assert len(xm) - int(N.sum()) == gain
                family = np.concatenate((xm, S[~N]))
                assert len(family) == len(S) + gain
                assert all(np.all((u & family[:i]) != 0) for i, u in enumerate(family))
                rank = {t: i for i, t in enumerate(masks)}
                def encode(ts):
                    return hex(sum(1 << rank[int(t)] for t in ts))
                best = (gain, (a, b, c), len(xm), int(N.sum()), encode(xm), encode(S[N]))

    print(dict(n=n, triangulations=len(masks), star=len(S), triples=len(gains),
               saturated=gains.count(0), pool_range=(min(sizes), max(sizes)),
               max_gain=max(gains), best_family=len(S) + max(gains),
               min_full_pool_slack_K_and_pool_size=min(full_slacks)), flush=True)
    if best:
        print("Witness (gain,K,|X|,|N|,X,N); bit i denotes the ith triangulation "
              "in increasing mask order, zero-based; chord bits in lexicographic order:",
              best, flush=True)

for n in (9, 10, 11):
    sweep(n)
```
