```python
from itertools import combinations
from math import gcd
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def mask(points):
    return sum(1 << x for x in points)

def points(m):
    return [i for i in range(int(m).bit_length()) if int(m) >> i & 1]

def subs(m):
    s = m
    while True:
        yield s
        if not s:
            break
        s = (s - 1) & m

def shifts(m, n):
    full = (1 << n) - 1
    return {((m << t) & full) | (m >> (n - t)) for t in range(n)}

def orbit(B, n):
    return set().union(*(shifts(mask((a*x) % n for x in points(B)), n)
                         for a in range(1, n) if gcd(a, n) == 1))

def run():
    print("Counts use one B per affine orbit, all distinct T for that B,"
          " and distinct supports per (B,T).", flush=True)
    for n in (13, 15, 17, 19):
        for b in (4, 5):
            seen = orbit((1 << b) - 1, n)
            reps = labelled_B = pairs = 0
            counts = [0, 0, 0]
            max_side = max_def = excess_cases = 0
            excess_example = None
            for comb in combinations(range(n), b):
                B = mask(comb)
                if B in seen:
                    continue
                orb = orbit(B, n)
                seen.update(orb)
                reps += 1
                labelled_B += len(orb)
                D = sorted(shifts(B, n))
                blocks = np.array(D, dtype=np.int64)
                weights = 1 << np.arange(len(D), dtype=np.int64)

                def signature(X):
                    return ((X[:, None] & blocks) == blocks) @ weights

                for T in D:
                    if T == B:
                        continue
                    pairs += 1
                    V = B | T
                    k = (B & ~T).bit_count()
                    inside = [d for d in D if d & V == d]
                    if len(inside) > k + 1:
                        excess_cases += 1
                        if excess_example is None:
                            excess_example = (points(B), points(T), k, len(inside))
                    supports = {V} | {V | d for d in D if (d & ~V).bit_count() <= 2}
                    for U in sorted(supports):
                        counts[(U ^ V).bit_count()] += 1
                        R = np.array([T | s for s in subs(U ^ T)
                                      if (T | s) & B != B], dtype=np.int64)
                        L = np.array([B | s for s in subs(U ^ B)
                                      if (B | s) & T != T], dtype=np.int64)
                        assert len(R) == len(L) == ((1 << k) - 1) << (U ^ V).bit_count()
                        sr, sl = signature(R), signature(L)
                        adj = (sr[:, None] & sl) == 0
                        mate = maximum_bipartite_matching(csr_matrix(adj), perm_type="column")
                        matched = np.flatnonzero(mate >= 0)
                        assert len(set(mate[matched])) == len(matched)
                        for x, y in zip(R[matched].tolist(), L[mate[matched]].tolist()):
                            assert not any((x & y & d) == d for d in D)
                        deficiency = len(R) - len(matched)
                        max_side = max(max_side, len(R))
                        max_def = max(max_def, deficiency)
                        if not deficiency:
                            continue

                        H = mate < 0
                        while True:
                            N = adj[H].any(axis=0)
                            new = H.copy()
                            new[matched] |= N[mate[matched]]
                            if np.array_equal(new, H):
                                break
                            H = new
                        h, neighbors = R[H].tolist(), L[N].tolist()
                        assert len(h) - len(neighbors) == deficiency
                        F = ({B | s for s in subs(U ^ B)} - set(neighbors)) | set(h)
                        cert = signature(np.array(sorted(F), dtype=np.int64))
                        assert np.all((cert[:, None] & cert) != 0)
                        size = len(F) << (n - U.bit_count())
                        baseline = 1 << (n - b)
                        assert size - baseline == deficiency << (n - U.bit_count())
                        print("COUNTEREXAMPLE", dict(n=n, B=points(B), T=points(T),
                              U=points(U), H=list(map(points, h)),
                              N=list(map(points, neighbors)), family_size=size,
                              baseline=baseline, gain=size-baseline), flush=True)
                        return
            print(dict(n=n, b=b, B_orbits=reps, labelled_B=labelled_B, BT_pairs=pairs,
                       supports_by_extra_points=counts, largest_side=max_side,
                       max_Hall_deficiency=max_def, base_pairs_above_k_plus_1=excess_cases,
                       first_such_example_B_T_k_blockcount=excess_example), flush=True)
run()
```
