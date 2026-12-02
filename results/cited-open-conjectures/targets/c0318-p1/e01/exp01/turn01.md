```python
from collections import Counter, deque
from functools import cache
from itertools import combinations
from math import comb

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def crosses(x, y):
    a, b = x
    c, d = y
    return a < c < b < d or c < a < d < b

def catalan(k):
    return comb(2 * k, k) // (k + 1)

def experiment(n):
    chords = [(a, b) for a, b in combinations(range(n), 2)
              if 1 < b - a < n - 1]
    bit = {c: 1 << i for i, c in enumerate(chords)}

    @cache
    def triangulate(a, b):
        if b - a <= 2:
            return (0,)
        return tuple(x | y | bit.get((a, k), 0) | bit.get((k, b), 0)
                     for k in range(a + 1, b)
                     for x in triangulate(a, k)
                     for y in triangulate(k, b))

    masks = sorted(triangulate(0, n - 1))
    assert len(masks) == len(set(masks)) == catalan(n - 2)
    assert all(t.bit_count() == n - 3 for t in masks)
    e = (0, 2)
    S = np.array([t for t in masks if t & bit[e]], dtype=np.uint64)
    O = np.array([t for t in masks if not t & bit[e]], dtype=np.uint64)
    assert len(S) == catalan(n - 3)
    graph = csr_matrix((O[:, None] & S[None, :]) == 0)

    short = [(a, b) for a, b in chords if min(b - a, n - b + a) in (2, 3)]
    has = {c: (O & np.uint64(bit[c])) != 0 for c in short}
    seed = ((1, 4), (4, 6), (6, 8))
    triples = [q for q in combinations(short, 3)
               if sum(crosses(e, c) for c in q) == 1
               and not any(crosses(a, b) for a, b in combinations(q, 2))]
    triples.remove(seed)
    triples.insert(0, seed)

    gains = Counter()
    pool_sizes = []
    total_matched = 0
    best_full = None
    witness = None
    for q in triples:
        a, b, c = (has[chord] for chord in q)
        ids = np.flatnonzero((a & b) | (a & c) | (b & c))
        g = graph[ids, :]
        mate = maximum_bipartite_matching(g, perm_type="column")
        assert len(mate) == len(ids)
        ok = mate >= 0
        m = int(ok.sum())
        assert len(np.unique(mate[ok])) == m
        assert not np.any(O[ids[ok]] & S[mate[ok]])
        gain = len(ids) - m
        gains[gain] += 1
        pool_sizes.append(len(ids))
        total_matched += m
        neighbors = np.count_nonzero(np.bincount(g.indices, minlength=len(S)))
        full_gain = len(ids) - neighbors
        if best_full is None or full_gain > best_full[0]:
            best_full = (int(full_gain), q, len(ids), int(neighbors))
        if q == seed:
            assert len(ids) == {10: 202, 11: 657}[n]
            print("seed:", dict(n=n, star=len(S), pool=len(ids), matching=m,
                                disjoint_edges=g.nnz, neighbors=int(neighbors),
                                maximum_gain=gain), flush=True)

        if gain and (witness is None or gain > witness[0]):
            owner = np.full(len(S), -1, dtype=int)
            owner[mate[ok]] = np.flatnonzero(ok)
            X = ~ok
            N = np.zeros(len(S), dtype=bool)
            queue = deque(np.flatnonzero(X))
            while queue:
                i = queue.popleft()
                for j in g.indices[g.indptr[i]:g.indptr[i + 1]]:
                    if not N[j]:
                        N[j] = True
                        r = owner[j]
                        assert r >= 0, "augmenting path contradicts maximality"
                        if not X[r]:
                            X[r] = True
                            queue.append(r)
            outsiders = O[ids[X]]
            assert np.array_equal(N, ((outsiders[:, None] & S[None, :]) == 0).any(axis=0))
            assert int(X.sum()) - int(N.sum()) == gain
            family = list(map(int, outsiders)) + list(map(int, S[~N]))
            assert len(set(family)) == len(S) + gain
            assert all(t & u for t, u in combinations(family, 2))
            # Bit i selects the i-th member of P in ascending numeric chord-mask order.
            selector = sum(1 << int(i) for i in np.flatnonzero(X))
            witness = (gain, q, int(X.sum()), int(N.sum()), len(family), hex(selector))

    print("summary:", dict(n=n, triples=len(triples), pool_range=(min(pool_sizes), max(pool_sizes)),
                           gain_histogram=dict(sorted(gains.items())), verified_pairs=total_matched,
                           best_full_pool_exchange_gain_Q_P_N=best_full), flush=True)
    if witness:
        print("Hall certificate (gain,Q,|X|,|N(X)|,|family|,X selector):", witness, flush=True)

for n in (10, 11):
    experiment(n)
```
