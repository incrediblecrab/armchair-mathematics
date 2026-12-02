```python
from functools import cache
from itertools import combinations
from math import comb

import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching


def crosses(e, f):
    a, b = e
    c, d = f
    return a < c < b < d or c < a < d < b


def catalan(k):
    return comb(2 * k, k) // (k + 1)


def search(n):
    def length(e):
        d = e[1] - e[0]
        return min(d, n - d)

    chords = [e for e in combinations(range(n), 2) if length(e) >= 2]
    bit = {e: 1 << i for i, e in enumerate(chords)}
    ear = (0, 2)

    @cache
    def triangulate(a, b):
        if b == a + 1:
            return (0,)
        return tuple(
            L | R | bit.get((a, k), 0) | bit.get((k, b), 0)
            for k in range(a + 1, b)
            for L in triangulate(a, k)
            for R in triangulate(k, b)
        )

    masks = sorted(triangulate(0, n - 1))
    assert len(set(masks)) == len(masks) == catalan(n - 2)
    assert all(t.bit_count() == n - 3 for t in masks)
    T = np.array(masks, dtype=np.uint64)
    in_star = (T & bit[ear]) != 0
    S, O = T[in_star], T[~in_star]
    assert len(S) == catalan(n - 3)

    disjoint = (O[:, None] & S[None, :]) == 0
    graph = csr_matrix(disjoint)
    eligible = [e for e in chords if e != ear and length(e) in (2, 3)]
    contains = {e: (O & bit[e]) != 0 for e in eligible}

    tested = saturated = total_G = total_matched = 0
    sizes = []
    min_full_slack = None
    max_gain = 0
    witness = None

    for D in combinations(eligible, 3):
        if not any(length(e) == 3 for e in D) or not any(crosses(e, ear) for e in D):
            continue
        if any(crosses(e, f) for e, f in combinations(D, 2)):
            continue
        a, b, c = (contains[e] for e in D)
        ids = np.flatnonzero((a & b) | (a & c) | (b & c))
        G = O[ids]
        mate = maximum_bipartite_matching(graph[ids], perm_type="column")
        assert len(mate) == len(G)
        hit = mate >= 0
        nu = int(hit.sum())
        assert len(np.unique(mate[hit])) == nu
        assert np.all((G[hit] & S[mate[hit]]) == 0)

        gain = len(G) - nu
        tested += 1
        saturated += int(gain == 0)
        total_G += len(G)
        total_matched += nu
        sizes.append(len(G))
        full_nbrs = int(disjoint[ids].any(axis=0).sum())
        record = (full_nbrs - len(G), D, len(G), full_nbrs)
        if min_full_slack is None or record < min_full_slack:
            min_full_slack = record

        if gain > max_gain:
            max_gain = gain
            owner = np.full(len(S), -1, dtype=int)
            owner[mate[hit]] = np.flatnonzero(hit)
            reached = ~hit
            frontier = np.flatnonzero(reached)
            while frontier.size:
                neighbors = disjoint[ids[frontier]].any(axis=0)
                back = owner[neighbors]
                assert np.all(back >= 0)
                frontier = back[~reached[back]]
                reached[frontier] = True

            X = [int(x) for x in G[reached]]
            # Recompute the full neighborhood from the original chord masks.
            N = [any((x & int(s)) == 0 for x in X) for s in S]
            F = X + [int(s) for s, excluded in zip(S, N) if not excluded]
            assert len(X) - sum(N) == gain
            assert len(set(F)) == len(F) == len(S) + gain
            assert all(x & y for x, y in combinations(F, 2))
            # Bit i selects masks[i], in increasing numerical mask order.
            index = {x: i for i, x in enumerate(masks)}
            witness = dict(triple=D, X_size=len(X), N_size=sum(N), F_size=len(F),
                           X_index_bits=hex(sum(1 << index[x] for x in X)))

    print(dict(n=n, triangulations=len(T), star=len(S), triples=tested,
               saturated=saturated, G_range=(min(sizes), max(sizes)),
               total_G=total_G, total_matched=total_matched, max_gain=max_gain,
               min_full_slack_triple_G_N=min_full_slack), flush=True)
    if witness is not None:
        print("COUNTEREXAMPLE", witness, flush=True)


for n in (9, 10, 11):
    search(n)
```
