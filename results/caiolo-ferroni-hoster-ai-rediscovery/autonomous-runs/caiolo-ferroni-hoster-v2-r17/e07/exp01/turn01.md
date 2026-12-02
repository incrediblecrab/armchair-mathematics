```python
from collections import Counter
from functools import cache
from fractions import Fraction
from itertools import product
from math import comb
import numpy as np

# Type (d,m,e): dimension d, radical dimension d-m, quotient determinant character e.
modes = ("zero", "square", "zero+square")

@cache
def characters(q):
    squares = {i*i % q for i in range(1, q)}
    return np.array([0] + [1 if i in squares else -1 for i in range(1, q)])

@cache
def projective(q, d):
    if not d:
        return np.empty((0, 0), dtype=np.int64)
    return np.array([(0,)*i + (1,) + tail for i in range(d)
                     for tail in product(range(q), repeat=d-i-1)], dtype=np.int64)

def rank_mod(rows, q):
    a = rows.copy()
    r = 0
    for j in range(a.shape[1]):
        nz = np.flatnonzero(a[r:, j])
        if not len(nz):
            continue
        p = r + nz[0]
        a[[r, p]] = a[[p, r]]
        a[r] = a[r] * pow(int(a[r, j]), -1, q) % q
        a[r+1:] = (a[r+1:] - a[r+1:, j:j+1]*a[r]) % q
        r += 1
    return r

@cache
def profile(q, T):
    d, m, e = T
    if not d:
        return {}, (0, 0, 0), (0, 0, 0)
    char = characters(q)
    diag = np.ones(m, dtype=np.int64)
    if e == -1:
        assert m
        diag[-1] = int(np.flatnonzero(char == -1)[0])
    P = projective(q, d)
    squares = P[:, :m]**2
    values = char[(squares @ diag) % q]
    masks = (values == 0, values == 1, values != -1)
    sizes = tuple(int(mask.sum()) for mask in masks)
    spans = tuple(rank_mod(P[mask], q) for mask in masks)

    # The same normalized vectors enumerate hyperplane covectors.
    free = np.any(P[:, m:] != 0, axis=1)
    inv = np.array([pow(int(a), -1, q) for a in diag], dtype=np.int64)
    norms = char[(squares @ inv) % q]
    children = {}
    def add(mm, ee, count):
        count = int(count)
        if count:
            assert 0 <= mm <= d-1 and (mm or ee == 1)
            children[d-1, mm, ee] = count
    add(m, e, free.sum())
    for s in (-1, 1):
        add(m-1, e*s, ((~free) & (norms == s)).sum())
    # An isotropic nonradical normal removes a hyperbolic plane from the quotient.
    add(m-2, e*int(char[-1]), ((~free) & (norms == 0)).sum())
    assert sum(children.values()) == (q**d-1)//(q-1)
    return children, sizes, spans

@cache
def below(q, T):
    d = T[0]
    level = {T: 1}
    out = dict(level)
    flags = 1
    gaussian = 1
    for c in range(1, d+1):
        nxt = Counter()
        for W, n in level.items():
            for U, a in profile(q, W)[0].items():
                nxt[U] += n*a
        flags *= (q**c-1)//(q-1)
        assert all(n % flags == 0 for n in nxt.values())
        counts = {U: n//flags for U, n in nxt.items()}
        gaussian = gaussian*(q**(d-c+1)-1)//(q**c-1)
        assert sum(counts.values()) == gaussian
        out.update(counts)
        level = nxt  # raw chains, including every unspanned intermediate type
    return out

def compute(q, top, mode):
    r = top[0]
    types = sorted(W for W in below(q, top) if profile(q, W)[2][mode] == W[0])
    assert types[0] == (0, 0, 1) and types[-1] == top
    dims = [W[0] for W in types]
    Z = [[below(q, W).get(U, 0) for U in types] for W in types]
    last = len(types)-1

    @cache
    def flag(i, mask):
        if not mask:
            return 1
        k = mask.bit_length()
        rest = mask ^ (1 << (k-1))
        return sum(n*flag(j, rest) for j, n in enumerate(Z[i]) if n and dims[j] == k)

    full = (1 << (r-1))-1
    beta = [flag(last, s) for s in range(full+1)]
    for bit in (1 << i for i in range(r-1)):
        for s in range(full+1):
            if s & bit:
                beta[s] -= beta[s ^ bit]
    assert min(beta) >= 0
    g = [0]*((r-1)//2+1)
    for s in range(1 << (r-2)):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[full ^ s]
    h = [0]*r
    for k, a in enumerate(g):
        for j in range(r-2*k):
            h[k+j] += a*comb(r-1-2*k, j)

    # Independent inversion from Definitions 2.4, 2.8 and 3.1.
    # Rows aggregate over lower endpoints of fixed type in one upper representative.
    N = len(types)
    M = [[0]*N for _ in types]
    H = []
    for i, d in enumerate(dims):
        M[i][i] = 1
        for j in range(i):
            M[i][j] = -sum(Z[i][k]*M[k][j] for k in range(j, i))
        hi = [0]*d if d else [1]
        for j in range(i):
            if not Z[i][j]:
                continue
            gap = d-dims[j]
            p = [0]*(gap+1)
            for k in range(j, i+1):
                if Z[i][k] and M[k][j]:
                    p[dims[k]-dims[j]] += (-1)**gap * Z[i][k]*M[k][j]
            assert sum(p) == 0
            quot = 0
            for b in range(gap-1, -1, -1):
                quot += p[b+1]
                for a, v in enumerate(H[j]):
                    hi[a+b] += quot*v
        H.append(hi)
    assert h == H[-1]
    flats = tuple(sum(n for j, n in enumerate(Z[-1]) if dims[j] == k)
                  for k in range(r+1))
    assert flats[1] == profile(q, top)[1][mode]
    return tuple(g), tuple(h), flats

ell = (6, 6, 1)
ell_sub = below(3, ell)
check = (profile(3, ell)[1][0], ell_sub[2, 0, 1], ell_sub[4, 2, 1],
         profile(3, (4, 2, 1))[2][0])
assert check == (112, 280, 280, 2)
print("elliptic check (points, singular lines, special 4-spaces, their span rank):", check)

results = []
for q in (3, 5):
    for r in (6, 5, 7):
        for e in (1, -1):
            for mode, name in enumerate(modes):
                g, h, flats = compute(q, (r, r, e), mode)
                assert min(g) > 0
                A, B, C = g[:3]
                if len(g) == 3:
                    disc = B*B-4*A*C
                    metric = Fraction(4*A*C, B*B)
                else:
                    D = g[3]
                    disc = B*B*C*C - 4*A*C**3 - 4*B**3*D - 27*A*A*D*D + 18*A*B*C*D
                    metric = Fraction(disc, B*B*C*C)
                results.append((q, r, e, name, g, disc, metric))
                print((q, r, e, name), "points", flats[1], "Gamma", g, "disc", disc)
                if disc < 0 or (q, r, e, mode) == (3, 6, 1, 0):
                    print("  H* constant first:", h, "flats by rank:", flats)
for r in (5, 6, 7):
    rows = [row for row in results if row[1] == r]
    best = (min if r == 7 else max)(rows, key=lambda row: row[-1])
    print("rank", r, "negative/zero/positive discriminants:",
          tuple(sum((row[-2] > 0)-(row[-2] < 0) == s for row in rows) for s in (-1, 0, 1)),
          "extremal parameter", best[:4],
          "min disc/(B*C)^2" if r == 7 else "max 4AC/B^2", best[-1])
```
