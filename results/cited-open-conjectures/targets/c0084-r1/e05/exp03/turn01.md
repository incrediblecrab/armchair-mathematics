```python
import numpy as np
from collections import Counter

def experiment(m):
    n, k = 4*m, 2*m
    bar = lambda a: 2*n-1-a
    # Ranks 0,...,2n-1 encode 1,...,n,-n,...,-1.
    def window(A):
        first = sorted(a-1 if a > 0 else bar(-a-1) for a in A)
        rest = sorted(set(range(n)) - {abs(a)-1 for a in A})
        return np.array(first + rest, dtype=np.int16)
    def decode(p):
        return tuple(int(a+1 if a < n else -1-bar(a)) for a in p)

    low = list(range(1, m+1))
    u = window(low + list(range(2*m+1, 3*m)) + [3*m+1])
    h = window(low + [-(2*m+1), -(2*m+2)] + list(range(2*m+3, 3*m+1)))
    x, w = bar(h), bar(u)

    labels, maps = [], []
    for i in range(n):
        for j in range(i, n):
            for signed in ((True,) if i == j else (False, True)):
                a, b = i, bar(j) if signed else j
                r = np.arange(2*n, dtype=np.int16)
                r[a], r[b] = b, a
                r[bar(a)], r[bar(b)] = bar(b), bar(a)
                maps.append(r)
                labels.append((i+1, -(j+1) if signed else j+1))
    T = np.stack(maps)
    assert len(T) == n*n

    ii, jj = np.triu_indices(n, 1)
    def length(p):
        return ((p >= n).sum(axis=-1)
                + (p[..., ii] > p[..., jj]).sum(axis=-1)
                + (p[..., ii] > bar(p[..., jj])).sum(axis=-1))
    def minimal(p):
        return bool(np.all(np.diff(p[:k]) > 0) and
                    np.all(np.diff(p[k:]) > 0) and p[-1] < n)

    # u is minimal modulo J. Thus u <= p iff the sorted first k
    # signed letters of p dominate those of u coordinatewise.
    def above_u(P):
        return np.all(np.sort(P[:, :k], axis=1) >= u[:k], axis=1)

    # Independent full-group test in the original (unreversed) order:
    # greedily strip common right descents along a reduced word for w.
    if m == 3:
        v, stripping = w.copy(), []
        while True:
            desc = np.flatnonzero(v[:-1] > v[1:])
            if len(desc):
                s = int(desc[0])
                v[s], v[s+1] = v[s+1], v[s]
            elif v[-1] >= n:
                s = n-1
                v[-1] = bar(v[-1])
            else:
                break
            stripping.append(s)
        assert np.array_equal(v, np.arange(n)) and len(stripping) == length(w)

    def membership(P):
        good = above_u(P)
        if m == 3:
            Z = bar(P).copy()
            for s in stripping:
                if s == n-1:
                    mask = Z[:, s] >= n
                    Z[mask, s] = bar(Z[mask, s])
                else:
                    mask = Z[:, s] > Z[:, s+1]
                    Z[mask, s], Z[mask, s+1] = Z[mask, s+1], Z[mask, s]
            assert np.array_equal(good, np.all(Z == np.arange(n), axis=1))
        return good

    def cut_counts(P, good):
        bad1 = (P[:, :k] < 2*m).sum(axis=1) > m
        bad2 = np.all(P[:, :k] < 3*m, axis=1)
        assert np.array_equal(~good, bad1 | bad2)
        return int(bad1.sum()), int((bad2 & ~bad1).sum())

    L = int(length(w))
    assert minimal(u) and minimal(h) and membership(h[None, :])[0]
    N = T[:, h]
    good = membership(N)
    dx = int(good.sum())
    cuts_x = cut_counts(N, good)
    gaps = length(h) - length(N)
    upward = np.flatnonzero(good & (gaps > 0))
    defects, max_defects, positive_gaps = Counter(), Counter(), Counter()
    positives, survivors, positive_cuts = set(), [], set()
    for a in upward:
        p = N[a]
        NN = T[:, p]
        good2 = membership(NN)
        d = int(good2.sum())
        q = d-L
        defects[q] += 1
        if minimal(p):
            max_defects[q] += 1
        if q > 0:
            positives.add(labels[a])
            positive_cuts.add(cut_counts(NN, good2))
            positive_gaps[int(gaps[a])] += 1
            if minimal(p):
                survivors.append((labels[a], d, int(gaps[a])))
                if m == 3:
                    print("B12 survivor window y =", decode(bar(p)))

    expected = {(i, sign*j) for i in (2*m+1, 2*m+2)
                for j in range(3*m+1, n+1) for sign in (-1, 1)}
    if m == 3:
        print("B12 x =", decode(x), "w =", decode(w))
    print("m", m, "l(w),d(x)", (L, dx), "cuts at x", cuts_x,
          "upward by defect", dict(sorted(defects.items())),
          "maximal upward by defect", dict(sorted(max_defects.items())),
          "positive cuts", sorted(positive_cuts),
          "positive covers/noncovers", (positive_gaps[1], len(positives)-positive_gaps[1]),
          "positive label symmetric difference", sorted(positives ^ expected),
          "survivors (label,degree,gap)", survivors, flush=True)

for m in range(3, 13):
    experiment(m)
```
