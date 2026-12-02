```python
from collections import Counter
from functools import cache
from itertools import combinations
from math import comb

import numpy as np
from scipy.sparse import csr_matrix, vstack
from scipy.sparse.csgraph import maximum_bipartite_matching

def catalan(k):
    return comb(2 * k, k) // (k + 1)

def experiment(n):
    chords = [(i, j) for i in range(n) for j in range(i + 2, n)
              if j - i < n - 1]
    index = {d: k for k, d in enumerate(chords)}
    bit = {d: 1 << k for d, k in index.items()}

    @cache
    def triangulate(i, j):
        if j == i + 1:
            return (0,)
        return tuple(x | y | bit.get((i, k), 0) | bit.get((k, j), 0)
                     for k in range(i + 1, j)
                     for x in triangulate(i, k)
                     for y in triangulate(k, j))

    masks = sorted(triangulate(0, n - 1))
    assert len(set(masks)) == len(masks) == catalan(n - 2)
    assert all(t.bit_count() == n - 3 for t in masks)
    T = np.array(masks, dtype=np.uint64)
    stars = [T[(T & bit[d]) != 0] for d in chords]
    cap = catalan(n - 3)
    for (i, j), S in zip(chords, stars):
        assert len(S) == catalan(j - i - 1) * catalan(n - j + i - 1)

    actions = [[index[tuple(sorted(((s * i + h) % n, (s * j + h) % n)))]
                for i, j in chords] for s in (1, -1) for h in range(n)]
    seen = set()
    orbits = tested = tested_labelled = saturated = 0
    matching_sizes = []
    optima = Counter()
    best = cap
    certificate = None
    example = None

    for a, b in combinations(range(len(chords)), 2):
        if (a, b) in seen:
            continue
        orbit = {tuple(sorted((g[a], g[b]))) for g in actions}
        assert orbit.isdisjoint(seen)
        seen.update(orbit)
        orbits += 1
        A, B = stars[a], stars[b]
        common = A[(A & bit[chords[b]]) != 0]
        union_size = len(A) + len(B) - len(common)
        if union_size <= cap:
            continue
        tested += 1
        tested_labelled += len(orbit)
        L = A[(A & bit[chords[b]]) == 0]
        R = B[(B & bit[chords[a]]) == 0]
        if len(L) > len(R):
            L, R = R, L
        assert union_size == len(common) + len(L) + len(R)

        # Only zero full-mask intersections are edges; polygon sides have no bits.
        G = vstack([csr_matrix((L[i:i+96, None] & R) == 0)
                    for i in range(0, len(L), 96)], format="csr")
        mate = maximum_bipartite_matching(G, perm_type="column")
        matched = np.flatnonzero(mate >= 0)
        m = len(matched)
        assert len(mate) == len(L)
        assert len(np.unique(mate[matched])) == m
        assert np.all((L[matched] & R[mate[matched]]) == 0)
        opt = union_size - m
        matching_sizes.append(m)
        optima[opt] += 1

        if m == len(L):
            saturated += 1
            assert opt == max(len(A), len(B))
        else:
            # Alternating reachability: the independent set is reached left
            # vertices, unreached right vertices, and all common members.
            back = np.full(len(R), -1, dtype=int)
            back[mate[matched]] = matched
            zl = mate < 0
            zr = np.zeros(len(R), dtype=bool)
            queue = np.flatnonzero(zl).tolist()
            for u in queue:
                js = G.indices[G.indptr[u]:G.indptr[u+1]]
                new = js[~zr[js]]
                zr[new] = True
                rows = back[new]
                assert np.all(rows >= 0)
                queue.extend(rows[~zl[rows]].tolist())
                zl[rows] = True
            assert np.count_nonzero(~zl) + np.count_nonzero(zr) == m
            for u in np.flatnonzero(zl):
                assert zr[G.indices[G.indptr[u]:G.indptr[u+1]]].all()
            if opt > best:
                F = np.sort(np.concatenate((common, L[zl], R[~zr])))
                assert len(np.unique(F)) == len(F) == opt
                assert all(((F[i:i+64, None] & F) != 0).all()
                           for i in range(0, len(F), 64))
                ids = np.searchsorted(T, F)
                assert np.array_equal(T[ids], F)
                certificate = (chords[a], chords[b], opt,
                               hex(sum(1 << int(i) for i in ids)))
                best = opt
            print("unsaturated:", n, chords[a], chords[b],
                  "exclusive_sides,common,matching,optimum:",
                  len(L), len(R), len(common), m, opt, flush=True)

        if example is None and len(A) == len(B) == cap and len(common):
            example = (chords[a], chords[b], len(common), union_size, m, opt)
        del G

    assert len(seen) == comb(len(chords), 2)
    print("n,triangulations,ear_star:", n, len(T), cap)
    print("pair_orbits,total_labelled_pairs:", orbits, len(seen))
    print("skipped_orbits,tested_orbits,tested_labelled_pairs,saturated_orbits:",
          orbits - tested, tested, tested_labelled, saturated)
    print("matching_size_range:", min(matching_sizes), max(matching_sizes))
    print("tested_orbit_optimum:frequency:", sorted(optima.items()))
    print("noncrossing_ears_example (a,b,common,union,matching,optimum):", example)
    print("maximum_over_all_two_star_unions:", best, flush=True)
    if certificate is not None:
        print("WITNESS (a,b,size,membership_hex):", certificate, flush=True)
        print("Bit i selects the zero-based i-th triangulation in ascending integer"
              " chord-mask order; chord bits follow lexicographic endpoint order.")

for n in (10, 11, 12):
    experiment(n)
```
