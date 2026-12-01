```python
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import accumulate, groupby, product
from math import comb
import sympy as sp

slots = ({1, 2, 3}, {3, 4, 5, 6}, {6, 7, 8, 9}, {1, 5, 9})
d = tuple(map(len, slots))
grid = [(s, s + 1, 2*s, 16*s) for s in d]
hall = []
for m in range(16):
    union = set().union(*(slots[i] for i in range(4) if m >> i & 1))
    hall.append((len(union), tuple(i for i in range(4) if not (m >> i & 1))))

@cache
def rank(u):
    return min(k + sum(u[i] for i in outside) for k, outside in hall)

# A matching uses at most d[i] copies from class i. Thus rank factors
# through clipping at d[i]; in a flat, a clipped-full class must be full.
profiles = []
for u in product(*(range(s + 1) for s in d)):
    if all(rank(u[:i] + (u[i] + 1,) + u[i+1:]) == rank(u) + 1
           for i in range(4) if u[i] < d[i]):
        profiles.append(u)
profiles.sort(key=lambda u: (rank(u), u))
r = list(map(rank, profiles))
top = len(r) - 1
assert profiles[0] == (0, 0, 0, 0) and profiles[top] == d and r[top] == 9
print("flat profiles by rank:", [r.count(k) for k in range(10)], flush=True)

edges = [[] for _ in profiles]
for i, u in enumerate(profiles):
    for j in range(i + 1, top + 1):
        v = profiles[j]
        if all(a <= b for a, b in zip(u, v)):
            edges[i].append((j, *(a*(s+1) + b for a, b, s in zip(u, v, d))))

tables = {}
for k, s in enumerate(d):
    for n in grid[k]:
        vals = [*range(s), n]
        tables[k, n] = [comb(b, a) if a <= b else 0 for a in vals for b in vals]

def zeta_edges(n):
    a, b, c, e = (tables[k, n[k]] for k in range(4))
    return [[(j, a[p]*b[q]*c[t]*e[w]) for j, p, q, t, w in row]
            for row in edges]

def dual_chow(z):
    # A_uv = Z_uv*(-x)^gap, B_uv = Z_uv*(-1)^gap. The twisted
    # reverse kernel is A^{-1}B. Including its reduced diagonal -1,
    # Definition 2.4 gives C H* = A, C=(xA-B)/(x-1).
    # Thus C_uv = Z_uv*(-1)^gap*(1+x+...+x^gap). Solve its top column.
    h = [None] * (top + 1)
    h[top] = [1]
    for i in reversed(range(top)):
        D = 9 - r[i]
        j, weight = z[i][-1]
        assert j == top
        delta = [0] * (D + 1)
        delta[0] = weight if D % 2 else -weight
        for j, weight in z[i][:-1]:
            gap = r[j] - r[i]
            w = weight if gap % 2 else -weight
            for k, a in enumerate(h[j]):
                term = w*a
                delta[k] += term
                delta[k + gap + 1] -= term
        h[i] = list(accumulate(delta[:-1]))
    return h[0]

def gamma(h):
    g = []
    rem = h.copy()
    for k in range(5):
        a = rem[k]
        g.append(a)
        for j in range(9 - 2*k):
            rem[j+k] -= a*comb(8-2*k, j)
    assert not any(rem)
    return tuple(g)

def flag_gamma(z):
    # Independent check: count flags below each fixed upper flat, take
    # the Boolean Mobius transform, then apply Theorem 4.9.
    f = [[1] + [0]*((1 << max(0, k-1))-1) for k in r]
    for i in range(1, top):
        bit = 1 << (r[i]-1)
        for j, w in z[i]:
            for m, a in enumerate(f[i]):
                f[j][bit | m] += w*a
    beta = f[top]
    for k in range(8):
        for m in range(256):
            if m & (1 << k):
                beta[m] -= beta[m ^ (1 << k)]
    g = [0]*5
    for s in range(128):
        if not (s & (s << 1)):
            g[s.bit_count()] += beta[255 ^ s]
    return tuple(g)

x = sp.Symbol("x")

def variation(values):
    signs = [bool(v > 0) for v in values if v != 0]
    return sum(a != b for a, b in zip(signs, signs[1:]))

def sturm(h):
    k = next(i for i, a in enumerate(h) if a)
    p = sp.Poly.from_list(h[k:][::-1], x, domain=sp.ZZ)
    q = p.sqf_part()
    seq = q.to_field().sturm()
    left = variation((-1)**s.degree()*s.LC() for s in seq)
    right = variation(s.nth(0) for s in seq)
    return k, q.degree(), left, right

hist = Counter()
gammas = {}
failures = []
corners = {d, tuple(16*s for s in d)}
for n in product(*grid):
    z = zeta_edges(n)
    h = dual_chow(z)
    g = gammas[n] = gamma(h)
    cert = sturm(h)
    k, degree, left, right = cert
    hist[cert] += 1
    bad = left - right < degree
    if n in corners or bad:
        assert flag_gamma(z) == g
        print("tuple", n, "H* ascending", h, "gamma ascending", g,
              "(zero order, sqf degree, V(-inf), V(0))", cert, flush=True)
    if bad:
        failures.append(n)

print("tuples:", len(gammas), "distinct polynomials:", len(set(gammas.values())))
print("Sturm histogram:", dict(hist), "deficit tuples:", failures)
print("gamma coefficient ranges:",
      [(min(v), max(v)) for v in zip(*gammas.values())])

# Seek a short sign certificate shared by the entire finite grid.
# At t=p/q the integer evaluated here is q^4 G(p/q).
def scaled(g, t):
    p, q = t.numerator, t.denominator
    return sum(a*p**i*q**(4-i) for i, a in enumerate(g))

points = {-Fraction(p, q) for p in range(1, 41) for q in range(1, 65)}
points.update(-Fraction(1, 2**k) for k in range(7, 17))
points.update(-Fraction(2**k) for k in range(6, 13))
uniform = []
for t in sorted(points):
    lo = min(scaled(g, t) for g in gammas.values())
    if lo > 0:
        uniform.append((1, t, lo))
    else:
        hi = max(scaled(g, t) for g in gammas.values())
        if hi < 0:
            uniform.append((-1, t, hi))
print("common sign runs (sign, simplest t, signed integer nearest zero):")
for _, run in groupby(uniform, key=lambda a: a[0]):
    print(min(run, key=lambda a: (abs(a[1].numerator) + a[1].denominator,
                                  a[1].denominator)))
```
