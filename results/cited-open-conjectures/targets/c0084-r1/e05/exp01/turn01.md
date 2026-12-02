```python
from itertools import permutations, product, combinations
from collections import Counter
import numpy as np

def scan(n):
    P = [tuple(s*v for s, v in zip(signs, p))
         for p in permutations(range(1, n+1))
         for signs in product((1, -1), repeat=n)]
    idx = {p: i for i, p in enumerate(P)}
    N = len(P)
    e = idx[tuple(range(1, n+1))]
    ops = [(i, i, -1) for i in range(n)] + [
        (i, j, s) for i, j in combinations(range(n), 2) for s in (1, -1)]
    simple = [ops.index((i, i+1, 1)) for i in range(n-1)] + [n-1]

    def right(p, i, j, s):
        z = list(p)
        z[i], z[j] = s*p[j], s*p[i]
        return idx[tuple(z)]

    def inverse(p):
        z = [0]*n
        for j, v in enumerate(p, 1):
            z[abs(v)-1] = j if v > 0 else -j
        return idx[tuple(z)]

    R = np.empty((N, n*n), dtype=np.int32)
    for t, op in enumerate(ops):
        R[:, t] = np.fromiter((right(p, *op) for p in P), np.int32, count=N)
    inv = np.array([inverse(p) for p in P], dtype=np.int32)
    L = inv[R[inv]]
    ell = np.full(N, -1, dtype=np.int16)
    ell[e] = 0
    layers = [np.array([e], dtype=np.int32)]
    while True:
        candidates = np.unique(R[np.ix_(layers[-1], simple)])
        nxt = candidates[ell[candidates] < 0]
        if not len(nxt):
            break
        ell[nxt] = len(layers)
        layers.append(nxt)
    assert len(layers) == n*n+1 and np.all(ell >= 0)

    def interval(w):
        p, desc = w, []
        while p != e:
            s = next(s for s in simple if ell[R[p, s]] < ell[p])
            desc.append(s)
            p = R[p, s]
        inside = np.zeros(N, dtype=bool)
        inside[e] = True
        for s in reversed(desc):
            inside |= inside[R[:, s]]
        return inside

    def neg(p):
        return tuple(-v for v in p)

    windows = np.array(P, dtype=np.int16)
    stats, profiles, classes = Counter(), Counter(), Counter()
    example = None
    for k in range(1, n):
        J = simple[:k-1] + simple[k:]
        maximal = np.all(ell[R[:, J]] < ell[:, None], axis=1)
        M = np.flatnonzero(maximal)
        V = -windows[M, :k]
        for r in range(1, k+1):
            for a in range(k-r+1, n-r+1):
                C = a-k+r
                U = tuple(range(1, k-r+1)) + tuple(range(a+1, a+r+1))
                u = U + tuple(j for j in range(1, n+1) if j not in U)
                w = idx[neg(u)]
                height = int(ell[w])
                assert maximal[w] and height == n*n-r*C
                inside = interval(w)
                degree = inside[L].sum(axis=1)
                positive = inside & (degree > height)
                b = k - ((V > 0) & (V <= a)).sum(axis=1)
                d = ((V < 0) & (V >= -a)).sum(axis=1)
                choose2 = d*(d-1)//2
                predicted = np.where(b == r, choose2,
                            np.where(b == r+1, r*C-choose2, r*C))
                assert np.array_equal(inside[M], b >= r), (n,k,r,a,"membership")
                ok = inside[M]
                assert np.array_equal(degree[M[ok]]-height, predicted[ok]), (n,k,r,a,"defect")

                # Propagate positivity down actual full-group Bruhat covers,
                # without filtering witnesses by maximality or using the formula.
                reaches = positive.copy()
                for h in range(height-1, -1, -1):
                    A = layers[h][inside[layers[h]]]
                    near = L[A]
                    reaches[A] |= np.any(reaches[near] & (ell[near] == h+1), axis=1)
                zero = ok & (degree[M] == height)
                eligible = zero & reaches[M]
                exceptional = (r == 1) & (C == 1) & (b == 2) & (d == 2)
                assert np.array_equal(eligible, exceptional), (n,k,r,a,"exceptional class")
                stats.update(tops=1, pairs=int(ok.sum()), zero=int(zero.sum()),
                             eligible=int(eligible.sum()))
                for pos in np.flatnonzero(eligible):
                    x = M[pos]
                    near = L[x]
                    up = positive[near] & (ell[near] > ell[x])
                    det = np.flatnonzero(up & maximal[near])
                    i, j = sorted(-int(v) for v in V[pos] if v < 0)
                    t = ops.index((j-1, k, 1))
                    profiles[int(up.sum()), len(det)] += 1
                    if t not in det:
                        raise AssertionError((n,k,i,j,P[x],"predicted detector absent"))
                    for label in det:
                        gap = int(ell[near[label]]-ell[x])
                        classes["simple" if label in simple else
                                "nonsimple_cover" if gap == 1 else "noncover"] += 1
                    if n == 6 and (k,i,j) == (4,1,2):
                        example = dict(w=P[w], length=height, x=P[x],
                                       length_x=int(ell[x]), degree_x=int(degree[x]),
                                       positive_before_filter=int(up.sum()),
                                       maximal_detectors=[
                                           (ops[v], P[near[v]], int(ell[near[v]]),
                                            int(degree[near[v]])) for v in det])
    print("B", n, dict(stats), "detector classes", dict(classes),
          "(positive before, after):frequency", sorted(profiles.items()), flush=True)
    if example:
        print("Example (reflection indices zero-based):", example, flush=True)

for n in range(2, 7):
    scan(n)
```
