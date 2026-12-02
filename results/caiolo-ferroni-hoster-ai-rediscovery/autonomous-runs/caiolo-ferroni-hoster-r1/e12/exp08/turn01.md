```python
from itertools import combinations
from math import comb
from time import monotonic
import numpy as np
import sympy as sp

start = monotonic()
x = sp.Symbol("x")

def binary_rank(columns):
    piv = [0] * 9
    for v in columns:
        while v:
            j = v.bit_length() - 1
            if not piv[j]:
                piv[j] = v
                break
            v ^= piv[j]
    return sum(bool(v) for v in piv)

def configuration(profile):
    a, b, y, z = profile
    d = a + b
    # D is the first d legs. Its last a legs are in Y; the next y are Y-only.
    D = (1 << d) - 1
    Y = ((1 << (a + y)) - 1) << b
    cols = [255, 256]
    first, second = [], []
    for i in range(8):
        u = 1 << i
        w = u ^ 255
        first.append(u)
        second.append(w | (((Y >> i) & 1) << 8))
        cols.extend([u, w, w | 256] if D & u else [u, second[-1]])
    assert binary_rank(cols) == 9
    dep = 0
    for S in range(256):
        rank = binary_rank([second[i] if S >> i & 1 else first[i] for i in range(8)])
        expected = (S.bit_count() % 2 == 1 and (S & Y).bit_count() % 2 == 0)
        assert rank == 8 - int(expected), (profile, S, rank)
        dep += expected
    return tuple(cols), [(d, 3), (y, 2), (z, 2)], dep

def flat_levels(cols):
    weights = np.array([1 << i for i in range(len(cols))], dtype=np.uint32)
    masks = np.array([0], dtype=np.uint32)
    residues = np.array([cols], dtype=np.uint16)
    last = np.array([-1], dtype=np.int16)
    levels = [masks]
    for k in range(1, 10):
        mm, rr, ll = [], [], []
        for j in range(len(cols)):
            idx = np.flatnonzero((last < j) & (residues[:, j] != 0))
            if not len(idx):
                continue
            R = residues[idx]
            equal = R == R[:, j, None]
            # Generate along the lexicographically first basis of each flat.
            keep = ~equal[:, :j].any(axis=1)
            if not keep.any():
                continue
            R = R[keep]
            mm.append(masks[idx[keep]] | (equal[keep].astype(np.uint32) @ weights))
            rr.append(np.minimum(R, R ^ R[:, j, None]))
            ll.append(np.full(len(R), j, dtype=np.int16))
        masks, residues, last = map(np.concatenate, (mm, rr, ll))
        assert np.unique(masks).size == masks.size
        levels.append(masks)
    assert levels[-1].tolist() == [(1 << len(cols)) - 1]
    return levels

def orbits(masks, groups):
    key = masks & 3
    shift = 2
    for size, width in groups:
        pos = np.arange(shift, shift + size * width, width, dtype=np.uint32)
        digits = (masks[:, None] >> pos) & ((1 << width) - 1)
        digits.sort(axis=1)
        key |= np.bitwise_or.reduce(digits << pos, axis=1)
        shift += size * width
    _, ix, ids = np.unique(key, return_index=True, return_inverse=True)
    return masks[ix], ids.ravel()

def poly_from_incidence(M, reps, ids):
    # A H* = Z(-x), with A_FG=(-1)^gap (1+...+x^gap) for F <= G.
    P = [None] * 10
    P[9] = np.zeros((1, 10), dtype=object)
    P[9][0, 0] = 1
    for j in range(8, -1, -1):
        p = np.zeros((len(reps[j]), 10), dtype=object)
        p[:, 9-j] = (-1)**(9-j)
        for k in range(j+1, 10):
            gap = k-j
            weighted = P[k].copy()
            for h in range(1, gap+1):
                weighted[:, h:] += P[k][:, :-h]
            if gap % 2 == 0:
                weighted = -weighted
            for i, F in enumerate(reps[j]):
                sup = ids[k][(M[k] & F) == F]
                if sup.size:
                    counts = np.bincount(sup)
                    nz = counts.nonzero()[0]
                    p[i] += counts[nz].astype(object) @ weighted[nz]
        assert (p[:, 9-j:] == 0).all()
        assert np.array_equal(p[:, :9-j], p[:, :9-j][:, ::-1])
        P[j] = p
    return tuple(map(int, P[0][0, :9]))

def flag_gamma(M, reps, ids):
    # Independently count flags bottom-up by subflats, then use Theorem 4.9.
    flags = [None] * 10
    for k in range(1, 10):
        f = np.zeros((len(reps[k]), 1 << (k-1)), dtype=object)
        f[:, 0] = 1
        for j in range(1, k):
            bit = 1 << (j-1)
            for i, F in enumerate(reps[k]):
                subs = ids[j][(M[j] & F) == M[j]]
                if subs.size:
                    counts = np.bincount(subs)
                    nz = counts.nonzero()[0]
                    f[i, bit:2*bit] = counts[nz].astype(object) @ flags[j][nz]
        flags[k] = f
    beta = list(map(int, flags[9][0]))
    maximal = beta[-1]
    for j in range(8):
        for S in range(256):
            if S & (1 << j):
                beta[S] -= beta[S ^ (1 << j)]
    g = [0]*5
    for S in range(128):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[255 ^ S]
    return tuple(g), maximal

def gamma(H):
    g = []
    for j in range(5):
        g.append(H[j] - sum(g[i]*comb(8-2*i, j-i) for i in range(j)))
    assert all(H[k] == sum(g[i]*comb(8-2*i, k-i) for i in range(5)
                           if 0 <= k-i <= 8-2*i) for k in range(9))
    return tuple(g)

def sturm_ends(p):
    seq = p.sturm()
    def variations(signs):
        s = [int(sp.sign(v)) for v in signs if v != 0]
        return sum(a != b for a, b in zip(s, s[1:]))
    return (variations([q.LC()*(-1)**q.degree() for q in seq]),
            variations([q.eval(0) for q in seq]))

seed = (1, 1, 3, 3)
profiles = [seed]
for i, j, k in combinations(range(1, 8), 3):
    p = (i, j-i, k-j, 8-k)
    if p != seed:
        profiles.append(p)
assert len(profiles) == 35

cache = {}
rows = []
for p in profiles:
    cols, groups, dep = configuration(p)
    if cols not in cache:
        M = flat_levels(cols)
        reps, ids = zip(*(orbits(m, groups) for m in M))
        H = poly_from_incidence(M, reps, ids)
        g = gamma(H)
        hp = sp.Poly.from_list(list(reversed(H)), x, domain=sp.QQ)
        V = sturm_ends(hp)
        if p == seed or V[0]-V[1] != 8:
            gf, maximal = flag_gamma(M, reps, ids)
            print("flag check", p, "rank sizes", list(map(len, M)),
                  "maximal chains", maximal, "flag gamma", gf, "H", H, flush=True)
            assert gf == g
        if V[0]-V[1] != 8:
            print("squarefree factors and negative-root counts",
                  [(q.as_expr(), e, sturm_ends(q)) for q, e in hp.sqf_list()[1]],
                  flush=True)
        signed = tuple(sign * sum(c*n**i*d**(4-i) for i, c in enumerate(g))
                       for n, d, sign in [(0,1,1), (-1,32,-1), (-1,4,1), (-1,1,-1)]) + (g[4],)
        cache[cols] = (g, V, signed)
        print("D,Y-only,neither", tuple(s for s, w in groups), "flats", sum(map(len, M)),
              "gamma ascending", g, "H Sturm(-inf,0)", V,
              "seconds", round(monotonic()-start, 1), flush=True)
    rows.append((p, dep, *cache[cols]))

print("profiles", len(rows), "distinct column lists", len(cache),
      "distinct gammas", len({r[2] for r in rows}),
      "dependent default transversals per profile", sorted({r[1] for r in rows}),
      "Sturm pairs", sorted({r[3] for r in rows}))
print("min signed cleared gamma evaluations at 0,-1/32,-1/4,-1 and leading coefficient:",
      tuple(map(min, zip(*(r[4] for r in rows)))))
```
