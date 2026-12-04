```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, combinations_with_replacement, product
from math import lcm
import numpy as np
from scipy.optimize import linprog

@cache
def rows(n, k):
    if k == 1:
        return ((n,),)
    return tuple((a,) + b for a in range(n + 1) for b in rows(n - a, k - 1))

@cache
def need(a, b):
    return max(0, sum(b) - sum(a),
               *(sum(b[:j + 1]) - sum(a[:j]) for j in range(len(a))))

def enumerator(d, mu):
    k = len(mu)
    @cache
    def transitions(i, u):
        caps = (mu[0] - u[0],) + tuple(
            min(mu[j] - u[j], u[j - 1] - u[j]) for j in range(1, k))
        out = []
        for v in rows(d[i], k):
            if any(x > c for x, c in zip(v, caps)):
                continue
            w = tuple(x + y for x, y in zip(u, v))
            if i == 7 or transitions(i + 1, w):
                out.append((v, w))
        return tuple(out)

    def enumerate_at(g=None):
        @cache
        def visit(i, u, prev):
            if i == 8:
                assert u == mu
                return ((),)
            return tuple((v,) + tail for v, w in transitions(i, u)
                         if i == 0 or g is None or need(prev, v) <= g[i - 1]
                         for tail in visit(i + 1, w, v))
        result = visit(0, (0,) * k, ())
        visit.cache_clear()
        return result
    return enumerate_at

def slacks(x, g):
    by_letter = x.cumsum(axis=0)
    by_row = x.cumsum(axis=1)
    return np.concatenate((
        x.ravel(),
        ((by_letter - x)[:, :-1] - by_letter[:, 1:]).ravel(),
        (np.asarray(g)[:, None] + (by_row - x)[:-1] - by_row[1:]).ravel()
    ))

@cache
def normals(k):
    # Directions in the fixed-margin space: the upper-left 7 x (k-1)
    # entries are free; the last row and column compensate.
    cols = []
    for r, j in product(range(7), range(k - 1)):
        x = np.zeros((8, k), dtype=np.int64)
        x[r, j] = x[-1, -1] = 1
        x[r, -1] = x[-1, j] = -1
        cols.append(slacks(x, (0,) * 7))
    return np.array(cols).T

def rank_lower_bound(w):
    p = 1009
    a = w.copy() % p
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, j])
        if not len(nz):
            continue
        s = r + int(nz[0])
        a[[r, s]] = a[[s, r]]
        q = pow(int(a[r, j]), -1, p)
        a[r + 1:] = (a[r + 1:] -
                     ((a[r + 1:, j:j + 1] * q) % p) * a[r]) % p
        r += 1
    return r

@cache
def hull_certificate(k, tight, h):
    w = np.unique(normals(k)[list(tight)], axis=0)
    w = w[np.any(w != 0, axis=1)]
    if rank_lower_bound(w) != 7 * (k - 1) - h:
        return "insufficient rank"
    # A strictly positive dependence proves every common tight inequality
    # is an equality everywhere. Accept only the exact integer identity.
    sol = linprog(np.ones(len(w)), A_eq=w.T, b_eq=np.zeros(w.shape[1]),
                  bounds=(1, None), method="highs")
    if not sol.success:
        return "no verified positive dependence"
    f = [Fraction(float(t)).limit_denominator(100000) for t in sol.x]
    den = lcm(*(v.denominator for v in f))
    z = [v.numerator * (den // v.denominator) for v in f]
    if min(z) <= 0 or any(w.astype(object).T @ np.array(z, dtype=object)):
        return "unverified rationalization"
    return "certified"

def classify(a, g):
    x = np.array(a, dtype=np.int64)
    s = np.array([slacks(v, g) for v in x])
    assert np.min(s) >= 0
    mid = next((i for i in range(3)
                if np.array_equal(3 * x[i], x.sum(axis=0))), None)
    h = 2 if mid is None else 1
    tight = tuple(map(int, np.flatnonzero(np.all(s == 0, axis=0))))
    status = hull_certificate(x.shape[2], tight, h)
    if status == "certified":
        if h == 2:
            # One supporting inequality for each edge, positive at its
            # opposite vertex, cuts out precisely the triangle in its plane.
            facets = all(np.any((s[i] > 0) & (s[(i+1)%3] == 0) &
                                (s[(i+2)%3] == 0)) for i in range(3))
        else:
            i, j = [i for i in range(3) if i != mid]
            facets = np.any((s[i] == 0) & (s[j] > 0)) and np.any(
                (s[j] == 0) & (s[i] > 0))
        if not facets:
            status = "missing supporting facet"
    return h, status

def boundary(d, g):
    lam = tuple(sum(g[i:]) for i in range(8))
    return lam, tuple(x + y for x, y in zip(lam, d))

for mu in ((6, 5, 2, 1), (6, 5, 3)):
    stats, outcomes, covered = Counter(), Counter(), Counter()
    examples, unresolved = {}, []
    for big in combinations(range(8), 2):
        d = tuple(4 if i in big else 1 for i in range(8))
        base = enumerator(d, mu)()
        doubled = enumerator(tuple(2*x for x in d), tuple(2*x for x in mu))
        theta = np.array([[need(a[i], a[i+1]) for i in range(7)] for a in base])
        grid = [range(max(0, y-x), y+1) for x, y in zip(d, d[1:])]
        profiles = {}
        for g in product(*grid):
            stats["clipped_profiles"] += 1
            ix = np.flatnonzero(np.all(theta <= g, axis=1))
            if len(ix) == 3:
                profiles[g] = tuple(map(int, ix))
        stats["base_three"] += len(profiles)
        stats["distinct_base_triples_within_margins"] += len(set(profiles.values()))
        certified = {}
        for g, ix in profiles.items():
            if any(g[:i] + (g[i]+1,) + g[i+1:] in profiles for i in range(7)):
                continue
            a = tuple(base[i] for i in ix)
            h, status = classify(a, g)
            twice = doubled(tuple(2*y for y in g))
            sums = {tuple(tuple(x+y for x, y in zip(r, s)) for r, s in zip(v, w))
                    for v, w in combinations_with_replacement(a, 2)}
            assert sums <= set(twice) and len(sums) == 4 + h
            outcomes[h, len(twice), status] += 1
            lam, nu = boundary(d, g)
            example = (lam, mu, nu, g, a)
            examples.setdefault((h, len(twice), status), example)
            if status == "certified":
                assert len(twice) == len(sums)
                certified[g] = h
            elif len(unresolved) < 5:
                unresolved.append(example)
            if len(twice) > 6:
                z = next(iter(set(twice) - sums))
                gm = tuple(max(*(need(v[i], v[i+1]) for v in a),
                               (need(z[i], z[i+1])+1)//2) for i in range(7))
                assert profiles[gm] == ix
                small = doubled(tuple(2*y for y in gm))
                print("doubled excess at maximal gap:", example,
                      "H(2) =", len(twice), "extra array =", z,
                      "minimum witness gaps =", gm, "H(2) there =", len(small),
                      flush=True)
                raise SystemExit
        for g in profiles:
            dims = {h for m, h in certified.items()
                    if all(x <= y for x, y in zip(g, m))}
            assert len(dims) <= 1
            covered[next(iter(dims), "unresolved")] += 1
    print("content", mu, "totals", dict(stats), flush=True)
    print("maximal profiles by (base affine dimension, exact H(2), hull check):",
          dict(outcomes), flush=True)
    print("all base-three profiles by certified dimension:", dict(covered))
    for label, ex in examples.items():
        print("example", label, "(lambda, mu, nu, gaps, base arrays) =", ex)
    if unresolved:
        print("first unresolved maximal profiles:", unresolved)
```
