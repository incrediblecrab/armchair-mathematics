```python
from itertools import combinations, product
from functools import lru_cache
from math import comb, lcm
import sympy as sp

t = sp.symbols("t")
I = sp.eye
S = [(0, 0, 0, 1)] + [
    tuple(a - int(i == j) for j in range(3)) + (-1,)
    for a in (0, 1) for i in range(3)
]
# In the quotient lattice, the first four unit-vector images are a Z-basis.
b = [I(4)[:, i] for i in range(4)] + [-sp.ones(4, 1)]
T = [(v,) + tuple(map(int, y)) for v in (-1, 1) for y in b]
Z = sp.Matrix.hstack(*b[1:])
assert Z**5 == I(4)
perms = [I(3)[:, list(p)] for p in [(0, 1, 2), (1, 0, 2), (1, 2, 0)]]

def dot(a, x):
    return sum(u*v for u, v in zip(a, x))

def lattice_enumerator(V):
    d = len(V[0])
    rows = [v + (1,) for v in V]
    assert sp.Matrix(rows).rank() == d+1
    facets = set()
    for subset in combinations(rows, d):
        ker = sp.Matrix(subset).nullspace()
        if len(ker) != 1:
            continue
        h = ker[0]
        a = tuple(map(int, h*lcm(*(int(x.q) for x in h))))
        values = [dot(a, v) for v in rows]
        if min(values) >= 0:
            facets.add(a)
        elif max(values) <= 0:
            facets.add(tuple(-x for x in a))
    bounds = [(min(c), max(c)) for c in zip(*V)]
    inequalities = [(a[:-1], a[-1]) for a in facets]

    @lru_cache(None)
    def points(k):
        box = product(*(range(k*lo, k*hi+1) for lo, hi in bounds))
        return [x for x in box if all(dot(n, x) + k*c >= 0
                                      for n, c in inequalities)]
    return points

def numerator(V, points, g):
    d = g.rows
    vertices = [sp.Matrix(v) for v in V]
    assert {tuple(g*v) for v in vertices} == set(V)
    power, total, order = I(d), sp.zeros(d), 0
    while True:
        total += power
        order += 1
        power = power*g
        if power == I(d):
            break
    # Orbit averages span the fixed polytope as a convex hull.
    av = [total*v/order for v in vertices]
    D = lcm(*(int(x.q) for v in av for x in v))
    r = sp.Matrix.hstack(*(v-av[0] for v in av)).rank()
    eq = [tuple(map(int, row)) for row in (g-I(d)).tolist() if any(row)]

    # Each residue class mod D has Ehrhart degree <= r. Hence multiplying
    # its series by (1-t^D)^(r+1) gives degree strictly below D*(r+1).
    N = [sum(all(dot(a, x) == 0 for a in eq) for x in points(k))
         for k in range(D*(r+1))]
    H = sum(t**k * sum((-1)**i * comb(r+1, i)*N[k-D*i]
                       for i in range(k//D+1)) for k in range(len(N)))
    det = (1-t)*sum(c*t**i for i, c in enumerate(g.charpoly().all_coeffs()))
    q = sp.cancel(det*H/(1-t**D)**(r+1))
    return q, (r, D, N)

pS, pT = lattice_enumerator(S), lattice_enumerator(T)
phi = {}
for i, s in enumerate(perms):
    q, data = numerator(S, pS, sp.diag(s, 1))
    print("seed", i, "(dimension, period bound, fixed counts)", data, "numerator", q)
    for j in range(5):
        h, data = numerator(T, pT, sp.diag(s.det(), Z**j))
        if j in (0, 1):
            print("prism", i, j, data, "numerator", h)
        # Direct-sum lattice and additive height: the join's fixed cone
        # series is the product of those of the two factors, as is det.
        phi[i,j] = sp.cancel(q*h)

assert all(phi[i,j] == phi[i,1] for i in range(3) for j in range(1,5))
sizes = (1, 3, 2)
for label, ch in [("trivial", (1,1,1)), ("sign", (1,-1,1)), ("standard", (2,0,-1))]:
    for c5, weight in [("trivial", 4), ("each nontrivial", -1)]:
        m = sp.Poly(sp.cancel(sum(n*c*(phi[i,0]+weight*phi[i,1])
                                  for i, (n,c) in enumerate(zip(sizes,ch)))/30), t)
        coeffs = list(reversed(m.all_coeffs()))
        print("multiplicities", label, c5, coeffs,
              "effective", all(x.is_Integer and x >= 0 for x in coeffs))
for j in (0,1):
    values = [phi[i,j].subs(t,1) for i in range(3)]
    print("volume", j, values, "sign inner product", dot((1,-3,2),values)/6)
```
