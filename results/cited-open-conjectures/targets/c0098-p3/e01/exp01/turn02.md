```python
from itertools import combinations, product
from math import comb
from collections import Counter
import sympy as sp

p = 7
X = sp.symbols("x y z")
A = [(0, 0, 0)] + [tuple(s if j == i else 0 for j in range(3))
                     for i in range(3) for s in (1, -1)]

def dot(a, b):
    return sum(s*t for s, t in zip(a, b))

def normalize(v):
    h = next(t % p for t in v if t % p)
    return tuple(t * pow(h, -1, p) % p for t in v)

def poly(f):
    return sp.Poly(f, *X, modulus=p)

directions = Counter(normalize(tuple(x-y for x, y in zip(a, b)))
                     for a, b in combinations(A, 2))
G = poly(sp.prod(dot(v, X) for v in directions))
M1, M2 = [poly(sum(dot(a, X)**j for a in A)) for j in (1, 2)]
print("p, |A|, D, pair multiplicities:", p, len(A), len(directions),
      sorted(directions.items()))
print("M1, M2:", M1.as_expr(), M2.as_expr())

def rank_mod(rows):
    basis = {}
    for row in rows:
        row = [s % p for s in row]
        for j in sorted(basis):
            if row[j]:
                c = row[j]
                row = [(s-c*t) % p for s, t in zip(row, basis[j])]
        j = next((i for i, t in enumerate(row) if t), None)
        if j is not None:
            c = pow(row[j], -1, p)
            basis[j] = [s*c % p for s in row]
    return len(basis)

PG = sorted({normalize(v) for v in product(range(p), repeat=3) if any(v)})
for e in range(4):
    mon = [(i, j, e-i-j) for i in range(e+1) for j in range(e-i+1)]
    rows = []
    for v in directions:
        for a in PG:
            if dot(v, a) % p == 0:
                # A binary restriction of degree e < p+1 is identically
                # zero iff it vanishes at all p+1 points on this line.
                m = [a[0]**i * a[1]**j * a[2]**k % p for i, j, k in mon]
                rows.append([t*b for t in v for b in m])
    rank = rank_mod(rows)
    dim = 3*len(mon)-rank
    print("e, constraints rank, tangent dimension, radial dimension:",
          e, rank, dim, comb(e+1, 2))

U = tuple(t**3 for t in X)
assert all(poly(dot(a, U) - dot(a, X)**3).is_zero for a in A)
H = poly(sp.Matrix([[t**p, t, u] for t, u in zip(X, U)]).det())
assert not H.is_zero
c = (M2*G).exquo(H)
assert c.total_degree() == 0
print("Exact identity M2*G = c*det(X^[7],X,U): c =", int(c.LC()) % p)
print("U =", U, "; interpolant P(T) = T^3 verified on all seven nodes")
```
