```python
from itertools import product, permutations
from functools import lru_cache
from collections import Counter
from math import factorial, prod, comb
import numpy as np

def coords(q):
    return np.indices((q, q, q), dtype=np.int16).reshape(3, -1).T

def idx(x, q):
    a, b, c = (x % q).T
    return (a.astype(np.int32)*q + b)*q + c

def tetra_test(q):
    P = coords(q)
    X = np.column_stack(((-P.sum(axis=1)) % q, P))
    J = X.sum(axis=1)//q
    delta = (P[:, None, :] - P[None, :, :]).reshape(-1, 3)
    diff = idx(delta, q).reshape(len(P), len(P))
    D = 12*(q-1) - (10*q-5)
    groups = [[] for _ in range(D+1)]
    for d in product(range(min(D, q-1)+1), repeat=4):
        if sum(d) <= D:
            groups[sum(d)].append(d)

    @lru_cache(None)
    def table(d):
        ok = (X <= q-1-np.array(d)).all(axis=1)
        return tuple(np.flatnonzero(ok & (J == j)) for j in range(4))

    def orbit(values):
        return factorial(4)//prod(factorial(n) for n in Counter(values).values())

    results = Counter()
    unresolved = []
    margins = []
    for sa in range(D+1):
        for a in groups[sa]:
            if a != tuple(sorted(a)):
                continue
            A = table(a)
            for sb in range(D-sa+1):
                sc = D-sa-sb
                for b in groups[sb]:
                    pairs = tuple(zip(a, b))
                    if pairs != tuple(sorted(pairs)):
                        continue
                    B = table(b)
                    U = [np.zeros(q**3, dtype=bool) for _ in range(4)]
                    for h in (1, 2, 3):
                        for i in range(4):
                            j = 5-h-i
                            if 0 <= j <= 3:
                                U[h][diff[np.ix_(A[i], B[j])]] = True
                    usize = [int(u.sum()) for u in U]
                    for c in groups[sc]:
                        if c != tuple(sorted(c)):
                            continue
                        C = table(c)
                        # At positive lengths a third-layer tetrahedron cannot
                        # attain 0. Use the nonzero payloads as the universe.
                        margin = max(usize[h] - int(U[h][0]) + len(C[h])
                                     - (q**3-1) for h in (1, 2, 3))
                        weight = orbit(pairs)*orbit(c)
                        results["canonical"] += 1
                        results["ordered"] += weight
                        margins.append(margin)
                        if margin > 0:
                            results["ordered_ruled_out_for_every_M"] += weight
                        else:
                            results["canonical_needing_actual_M"] += 1
                            if len(unresolved) < 6:
                                unresolved.append((a,b,c,margin))
    expected = sum((-1)**i * comb(12,i) * comb(D-i*q+11,11)
                   for i in range(D//q+1))
    assert results["ordered"] == expected
    print("tetra", q, dict(results), "min_best_intersection_lower_bound",
          min(margins), "unresolved_examples_as_deficits", unresolved, flush=True)

def bits(arr):
    return int.from_bytes(np.packbits(arr, bitorder="little").tobytes(), "little")

def cube_table(cap, q):
    f = np.zeros((3*q+1,q,q,q), dtype=bool)
    f[0,0,0,0] = True
    for v,n in zip(product((0,1), repeat=3), cap):
        step = 1
        while n:
            h = min(n,step)
            f[h:] |= np.roll(f[:-h], tuple(h*x for x in v), axis=(1,2,3))
            step *= 2
            n -= h
    return tuple(f[j*q].ravel() for j in (1,2,3))

def cube_extremes(q):
    profiles = sorted(set(permutations((q-1,)*4+(2,0,0,0))))
    P = coords(q)
    x,y,z = P.T
    perm = idx(-np.column_stack((x+y,y+z,z+x)), q)
    assert len(set(perm)) == q**3
    L,R = [],[]
    for c in profiles:
        T = cube_table(c,q)
        assert not T[0][0]
        L.append(tuple(bits(t) for t in T))
        neg = []
        for t in reversed(T):
            u = np.zeros(q**3,dtype=bool)
            u[perm] = t
            neg.append(bits(u))
        R.append(tuple(neg))
    empty = [0]*3
    hist = Counter()
    best = None
    for i,A in enumerate(L):
        for j,B in enumerate(R):
            sizes = tuple((a&b).bit_count() for a,b in zip(A,B))
            for h,n in enumerate(sizes):
                empty[h] += (n == 0)
            hist[sum(n>0 for n in sizes)] += 1
            if best is None or sum(sizes) < best[0]:
                best = (sum(sizes),sizes,profiles[i],profiles[j])
    print("cube",q,"extreme_ordered_pairs",len(L)*len(R),
          "empty_by_split",empty,"number_of_nonempty_splits_histogram",
          dict(sorted(hist.items())),"minimum_total_join",best, flush=True)

tetra_test(8)
cube_extremes(9)
```
