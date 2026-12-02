```python
from itertools import combinations, permutations
from functools import lru_cache, reduce
from collections import Counter
from math import gcd, lcm
import sympy as sp
from sympy.matrices.normalforms import hermite_normal_form

def representatives(q):
    n = 1 << q
    basis = tuple(1 << i for i in range(q))
    pool = (tuple(i for i in range(1, n) if i not in basis) if q == 4 else
            tuple(sum(basis[(i+j) % q] for j in range(k))
                  for k in (2, 3) for i in range(q)))
    def subset_xors(B):
        T = [0]
        for b in B:
            T += [x ^ b for x in T]
        return T

    perms = [subset_xors(p) for p in permutations(basis)]
    @lru_cache(None)
    def relabel(E):
        return min(tuple(sorted(p[e] for e in E)) for p in perms)

    @lru_cache(None)
    def inverse(B):
        T = subset_xors(B)
        if len(set(T)) != n:
            return None
        A = [0] * n
        for i, t in enumerate(T):
            A[t] = i
        return A

    C = Counter()
    for k in (range(3, 7) if q == 4 else range(3, 6)):
        for E in combinations(pool, k):
            S = tuple(sorted(basis + E))
            best = None
            for B in combinations(S, q):
                A = inverse(B)
                if A is not None:
                    key = relabel(tuple(sorted(A[e] for e in S if e not in B)))
                    if best is None or key < best:
                        best = key
            C[best] += 1
    return C

def prim(h):
    g = reduce(gcd, h)
    return tuple(x // g for x in h)

def origin_facet_heights(V):
    # Rays of {w : Vw >= 0}, stored by their full integral slack profiles.
    d = V.cols
    I = list(V.T.rref()[1])
    J = I + [i for i in range(V.rows) if i not in I]
    W = V[J, :] * V[I, :].inv()
    rays = []
    for j in range(d):
        col = W[:, j]
        den = lcm(*(int(x.q) for x in col))
        h = prim(tuple(int(x * den) for x in col))
        rays.append((h, ((1 << d) - 1) ^ (1 << j)))
    for j in range(d, V.rows):
        pos = [i for i, (h, _) in enumerate(rays) if h[j] > 0]
        neg = [i for i, (h, _) in enumerate(rays) if h[j] < 0]
        bit = 1 << j
        keep = [(h, z | (bit if h[j] == 0 else 0))
                for h, z in rays if h[j] >= 0]
        if neg and pos:
            incidence = [sum(1 << i for i, (_, z) in enumerate(rays) if (z >> t) & 1)
                         for t in range(j)]
            allr = (1 << len(rays)) - 1
            for p in pos:
                a, za = rays[p]
                for m in neg:
                    b, zb = rays[m]
                    z = za & zb
                    if z.bit_count() < d - 2:
                        continue
                    face, t = allr, z
                    while t and face.bit_count() > 2:
                        low = t & -t
                        face &= incidence[low.bit_length()-1]
                        t -= low
                    if face.bit_count() != 2:
                        continue
                    h = prim(tuple(a[j]*y - b[j]*x for x, y in zip(a, b)))
                    keep.append((h, z | bit))
        rays = keep
    return [h for h, _ in rays]

for q in (4, 5):
    n = 1 << q
    C = representatives(q)
    masks = [sum(1 << b for b in range(1, n) if (b & x).bit_count() % 2)
             for x in range(n)]
    planes = {a & b for a, b in combinations(masks[1:], 2)}
    stats = Counter()
    print("q =", q, flush=True)
    for E, mult in sorted(C.items(), key=lambda p: (len(p[0]), p[0])):
        S = tuple(1 << j for j in range(q)) + E
        d = len(S)
        stats[d, "all classes"] += 1
        stats[d, "all labeled"] += mult
        s_mask = sum(1 << a for a in S)
        covered = reduce(int.__or__, (b for b in planes if not b & s_mask), 0)
        if covered.bit_count() != n-1-d:
            continue
        stats[d, "rank classes"] += 1
        stats[d, "rank labeled"] += mult
        V = sp.Matrix([[(a & x).bit_count() % 2 for a in S] for x in range(1, n)])
        F = origin_facet_heights(V)
        sums = {sum(h) for h in F}
        if len(sums) != 1:
            continue
        D = sums.pop()
        if n % D:
            continue
        r = n // D
        H = hermite_normal_form(V.T)
        center = H.inv() * (sp.ones(d, 1) * sp.Rational(r, 2))
        if not all(t.q == 1 for t in center):
            continue
        stats[d, "G classes"] += 1
        stats[d, "G labeled"] += mult
        print("survivor: extra masks, multiplicity, index, origin facets, lattice index =",
              E, mult, r, len(F), H.det(), flush=True)
    for d in sorted({i for i, _ in stats}):
        print(d, {k: stats[d,k] for k in ("all classes", "rank classes", "G classes",
                                          "all labeled", "rank labeled", "G labeled")}, flush=True)
```
