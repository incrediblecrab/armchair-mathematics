```python
from itertools import combinations
from math import comb
from fractions import Fraction
import numpy as np
import sympy as sp

t = sp.symbols("t")
edges = {e: i for i, e in enumerate(combinations(range(7), 2))}
pentagon = [(i, (i + 1) % 5) for i in range(5)]
old = [(5, i, j) for i, j in pentagon] + [
    (i, (i + 1) % 5, (i + 3) % 5) for i in range(5)
]

def trim(v):
    j = len(v)
    while j and not v[j - 1]:
        j -= 1
    return v[:j]

def subset_ranks(faces, p):
    cols = []
    for face in faces:
        a, b, c = sorted(face)
        v = [0] * len(edges)
        for e, value in [((b, c), 1), ((a, c), -1), ((a, b), 1)]:
            v[edges[e]] = value % p
        cols.append(trim(tuple(v)))
    basis = [None] * len(edges)
    ranks = np.empty(1 << len(cols), dtype=np.int8)

    def visit(first, mask, rank):
        ranks[mask] = rank
        for j in range(first, len(cols)):
            v = cols[j]
            while v and (row := basis[len(v) - 1]) is not None:
                a = v[-1]
                v = trim(tuple((z - a * y) % p for z, y in zip(v, row)))
            child = mask | (1 << j)
            if not v:
                visit(j + 1, child, rank)
            else:
                pivot = len(v) - 1
                inv = pow(v[-1], -1, p)
                basis[pivot] = v if inv == 1 else tuple(z * inv % p for z in v)
                visit(j + 1, child, rank + 1)
                basis[pivot] = None

    visit(0, 0, 0)
    return ranks

def upper_zeta(a, n):
    for j in range(n):
        v = a.reshape(-1, 2, 1 << j, a.shape[1])
        v[:, 0] += v[:, 1]
    return a

def variations(signs):
    a = [s for s in signs if s]
    return sum(s != u for s, u in zip(a, a[1:]))

def compute(D, p):
    faces = old + [(6, i, j) for i, j in pentagon + list(D)]
    n = len(faces)
    N = 1 << n
    ranks = subset_ranks(faces, p)
    r = int(ranks[-1])
    flat = np.ones(N, dtype=bool)
    for j in range(n):
        v = ranks.reshape(-1, 2, 1 << j)
        flat.reshape(-1, 2, 1 << j)[:, 0] &= v[:, 0] < v[:, 1]
    R = (1 << 10) - 1
    assert flat[0] and flat[R] and flat[-1]
    assert int(ranks[R]) == (9 if p == 2 else 10)
    assert all(ranks[R ^ (1 << j)] == 9 for j in range(10))
    assert r == (13 if p == 2 and not D else 14)

    size = np.fromiter((i.bit_count() for i in range(N)), np.int8, count=N)
    assert np.all(ranks[size <= 3] == size[size <= 3])
    circuits4 = int(np.count_nonzero((size == 4) & (ranks == 3)))
    parity = 1 - 2 * (size.astype(np.int64) % 2)
    # Independent mu(F,E): signed sum of spanning subsets in the contraction.
    mu = upper_zeta(((ranks == r) * parity).reshape(N, 1), n)[:, 0] * parity

    levels = [np.flatnonzero(flat & (ranks == k)) for k in range(r + 1)]
    h = [np.zeros((len(f), r - k + 1), dtype=np.int64)
         for k, f in enumerate(levels)]
    for k in range(r + 1):
        h[k][:, r - k] = (-1) ** (r - k)
    limit = (1 << 63) - 1
    for k in range(r, -1, -1):
        f = levels[k]
        P = h[k]
        if k != r:
            assert np.all(P[:, -1] == 0)
            P = P[:, :-1]
            assert np.array_equal(P, P[:, ::-1])
        assert np.all(P >= 0)
        assert np.array_equal(P[:, 0], (-1) ** (r - k) * mu[f])
        if k == 0:
            H = list(map(int, P[0]))
            break
        w = P.shape[1]
        assert int(P.max()) * len(f) <= limit
        z = np.zeros((N, w), dtype=np.int64)
        z[f] = P
        upper_zeta(z, n)
        for l in range(k):
            gap = k - l
            upper = z[levels[l]]
            target = h[l]
            assert int(np.abs(target).max()) + (gap + 1) * int(upper.max()) <= limit
            for shift in range(gap + 1):
                if gap % 2:
                    target[:, shift:shift+w] += upper
                else:
                    target[:, shift:shift+w] -= upper

    d = r - 1
    rem = H.copy()
    gamma = []
    for j in range(d // 2 + 1):
        c = rem[j]
        gamma.append(c)
        for i in range(d - 2*j + 1):
            rem[j+i] -= c * comb(d - 2*j, i)
    assert not any(rem)
    G = sp.Poly.from_list(gamma[::-1], t, domain=sp.QQ)
    S = G.sqf_part()
    chain = S.sturm()
    vm = variations([sp.sign(q.LC()) * (-1)**int(q.degree()) for q in chain])
    vz = variations([sp.sign(q.eval(0)) for q in chain])
    print("D", D, "p", p, "rank", r, "flats", int(flat.sum()),
          "4-circuits", circuits4, "mu", int(mu[0]), "gamma", gamma,
          "(degG,degS,V-inf,V0)", (G.degree(), S.degree(), vm, vz), flush=True)
    return gamma

rows = [compute(D, p)
        for D in [(), ((0, 3),), ((0, 3), (1, 3)), ((0, 3), (1, 4))]
        for p in (2, 3)]

def scaled(g, q):
    a, b = q.numerator, q.denominator
    return sum(c * a**i * b**(len(g)-1-i) for i, c in enumerate(g))

if all(len(g) == 7 and g[6] > 0 and g[0] > 0 for g in rows):
    grid = sorted({-m * Fraction(2)**e for m in (1, 3, 5, 7) for e in range(-30, 13)})
    bands = []
    for q in grid:
        vals = [scaled(g, q) for g in rows]
        sign = 1 if min(vals) > 0 else -1 if max(vals) < 0 else 0
        if sign:
            if not bands or bands[-1][0] != sign:
                bands.append((sign, []))
            bands[-1][1].append(q)
    if [s for s, _ in bands] == [1, -1, 1, -1, 1, -1, 1]:
        cuts = [min(qs, key=lambda q: abs(q.numerator) + q.denominator)
                for _, qs in bands[1:-1]]
        mins = [min(g[-1] for g in rows)] + [
            min((-1)**j * scaled(g, q) for g in rows)
            for j, q in enumerate(cuts, 1)
        ] + [min(g[0] for g in rows)]
        print("common negative separators:", list(map(str, cuts)),
              "minimum signed scaled evaluations (including endpoints):", mins)
```
