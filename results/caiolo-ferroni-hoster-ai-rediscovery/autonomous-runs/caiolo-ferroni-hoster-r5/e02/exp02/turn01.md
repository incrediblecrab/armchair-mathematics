```python
from itertools import product, groupby
from functools import cache
from fractions import Fraction
from math import comb, prod
from collections import Counter
import numpy as np
import sympy as sp

I = range(4)
supports = [set(s) for s in ("1234", "3456", "5678", "7891")]
cuts = [(len(set().union(*(supports[i] for i in I if mask >> i & 1))),
         tuple(i for i in I if not (mask >> i & 1))) for mask in range(16)]

@cache
def rank(a):
    return min(u + sum(a[i] for i in outside) for u, outside in cuts)

# 4 denotes the whole type; four representatives suffice for matching rank.
flats = sorted((a for a in product(range(5), repeat=4)
                if all(rank(a[:i] + (a[i]+1,) + a[i+1:]) > rank(a)
                       for i in I if a[i] < 4)), key=lambda a: (rank(a), a))
r = list(map(rank, flats))
assert flats[0] == (0,)*4 and flats[-1] == (4,)*4 and r[-1] == 9
print("flat orbit counts by rank:", sorted(Counter(r).items()), flush=True)

indices = list(product(range(4), repeat=4))
index = {a: j for j, a in enumerate(indices)}
below = [[] for _ in flats]
above = [[] for _ in flats]
for j, b in enumerate(flats):
    for k in range(j):
        a = flats[k]
        if not all(a[i] <= b[i] for i in I):
            continue
        assert r[k] < r[j]
        if k != 0:
            # Number of a-subflats of a fixed b-flat.
            key = tuple(a[i] if b[i] == 4 and a[i] < 4 else 0 for i in I)
            c = prod(comb(b[i], a[i]) for i in I if b[i] < 4)
            below[j].append((k, index[key], c, 1 << (r[k]-1)))
        if j != len(flats)-1:
            above[k].append(j)

stable = [s for s in range(128) if not (s & (s << 1))]

def flag_gamma(m):
    weights = [prod(comb(mi, ki) for mi, ki in zip(m, a)) for a in indices]
    flags = [None]
    for j in range(1, len(flats)):
        f = [0] * (1 << (r[j]-1))
        f[0] = 1
        for k, key, c, bit in below[j]:
            n = weights[key] * c
            for mask, v in enumerate(flags[k]):
                f[bit + mask] += n*v
        flags.append(f)
    beta = flags[-1].copy()
    for i in range(8):
        bit = 1 << i
        for mask in range(256):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return tuple(sum(beta[255 ^ s] for s in stable if s.bit_count() == d)
                 for d in range(5))

def kernel_H(m):
    # Fixed-top recurrence from (Z_{-1} - x Z_{-x}) H = (1-x) Z_{-x}.
    # Combining the RHS with the top summand gives (-1)^(h+1) [h]_x.
    H = [None] * len(flats)
    H[-1] = (1,)
    for k in reversed(range(len(flats)-1)):
        a = flats[k]
        h = 9-r[k]
        p = [(-1)**(h+1)] * h
        for j in above[k]:
            b = flats[j]
            d = r[j]-r[k]
            n = prod(comb(m[i]-a[i], b[i]-a[i]) for i in I if b[i] < 4)
            for e, v in enumerate(H[j]):
                w = (-1)**(d+1) * n * v
                for l in range(d+1):
                    p[e+l] += w
        H[k] = tuple(p)
    return H[0]

def expand(g):
    return tuple(sum(g[i]*comb(8-2*i, k-i) for i in range(5)
                     if 0 <= k-i <= 8-2*i) for k in range(9))

C = np.empty((4,4,4,4,5), dtype=object)
for a in indices:
    C[a] = flag_gamma(tuple(5+k for k in a))
for axis in I:
    view = C.swapaxes(0, axis)
    dif = view.copy()
    for k in I:
        view[k] = dif[0]
        dif = dif[1:] - dif[:-1]
rows = [(a, tuple(map(int, C[a]))) for a in indices if any(C[a])]

def gamma(m):
    W = [[comb(v-5, k) for k in I] for v in m]
    g = [0]*5
    for a, row in rows:
        n = prod(W[i][a[i]] for i in I)
        if n:
            for j in range(5):
                g[j] += n*row[j]
    return tuple(g)

t = sp.Symbol("t")
def sturm(g):
    p = sp.Poly.from_list(list(reversed(g)), t, domain=sp.QQ)
    q = p.sqf_part()
    assert q.eval(0) != 0
    seq = q.sturm()
    def variations(values):
        signs = [1 if v > 0 else -1 for v in values if v != 0]
        return sum(a != b for a,b in zip(signs, signs[1:]))
    left = variations([s.LC()*(-1)**s.degree() for s in seq])
    right = variations([s.eval(0) for s in seq])
    return p.degree(), q.degree(), left, right

for m in [(5,5,5,5), (8,5,5,5), (5,8,5,5), (65536,32,5,256)]:
    g = gamma(m)
    assert expand(g) == kernel_H(m)
    print("kernel-verified", m, "gamma", g, flush=True)

stats = Counter()
bad = []
for m in product((5,8,32,256,65536), repeat=4):
    g = gamma(m)
    result = sturm(g)
    stats[result] += 1
    deg, sqdeg, left, right = result
    if left-right != sqdeg:
        bad.append(m)
print("625 Sturm results (degree, square-free degree, V(-inf), V(0)):", dict(stats))
if bad:
    m = bad[0]
    p = kernel_H(m)
    assert p == expand(gamma(m))
    print("counterexample", m, "H ascending", p, "H Sturm", sturm(p))
    print("total failures:", len(bad))

# Seek common separators of the nonzero Newton coefficient polynomials.
# Their weights prod_i binom(m_i-5, a_i) are nonnegative, with base weight 1.
def values_at(z):
    if z is None:
        return [row[4] for _,row in rows]
    n, d = z.numerator, z.denominator
    powers = [n**i * d**(4-i) for i in range(5)]
    return [sum(c*v for c,v in zip(row, powers)) for _,row in rows]

def common_sign(v):
    if v[0] > 0 and min(v) >= 0:
        return 1
    if v[0] < 0 and max(v) <= 0:
        return -1
    return 0

grid = sorted({-Fraction(j,16)*Fraction(2)**e for e in range(-20,17)
               for j in range(16,32)} | {-Fraction(j,k) for j in range(1,25)
                                          for k in range(1,33)})
classified = [(z, common_sign(values_at(z))) for z in grid]
usable = [(z,s) for z,s in classified if s]
points = []
for s, group in groupby(usable, key=lambda p:p[1]):
    z = min((z for z,_ in group), key=lambda z:(abs(z.numerator)+z.denominator, abs(z)))
    points.append((z,s))
print("nonzero Newton rows:", len(rows), "of 256")
print("common sign runs at finite negative arguments:", [(str(z),s) for z,s in points])
for z in [None] + [z for z,s in points] + [Fraction(0)]:
    v = values_at(z)
    s = common_sign(v)
    print("at", "-inf (leading)" if z is None else str(z),
          "common sign", s, "base", v[0], "min/max", (min(v),max(v)), "zeros", v.count(0))
```
