```python
from itertools import combinations, product
from fractions import Fraction
import numpy as np
import sympy as sp

edges = list(combinations(range(1, 6), 2)) + [(1, 6), (6, 7), (7, 8), (8, 2)]
bit = {edge: 1 << i for i, edge in enumerate(edges)}
L = bit[1, 2] | bit[2, 3]
K = bit[1, 2] | bit[1, 6]

def graphic_rank(mask):
    parent = list(range(9))
    def root(a):
        while parent[a] != a:
            a = parent[a]
        return a
    rank = 0
    while mask:
        b = mask & -mask
        mask ^= b
        a, c = edges[b.bit_length() - 1]
        a, c = root(a), root(c)
        if a != c:
            parent[a] = c
            rank += 1
    return rank

base = np.array([graphic_rank(i) for i in range(1 << len(edges))], dtype=np.int8)

def sample(u, v):
    r = base
    for line in [L]*u + [K]*v:
        r = np.concatenate((r, np.minimum(r + 1, r[np.arange(len(r)) | line])))
    assert r[-1] == 7
    masks = np.arange(len(r))
    flat = np.ones(len(r), dtype=bool)
    for i in range(len(edges) + u + v):
        b = 1 << i
        flat &= ((masks & b) != 0) | (r[masks | b] > r)
    F = [masks[flat & (r == j)] for j in range(8)]
    incidence = {(j, k): ((F[j][:, None] & F[k]) == F[k]).astype(np.int64)
                 for j in range(2, 7) for k in range(1, j)}
    ends, alpha = {}, [1]
    for S in range(1, 64):
        j = S.bit_length()
        T = S ^ (1 << (j - 1))
        ends[S] = (incidence[j, T.bit_length()] @ ends[T] if T
                   else np.ones(len(F[j]), dtype=np.int64))
        alpha.append(int(ends[S].sum()))
    beta = alpha.copy()
    for i in range(6):
        for S in range(64):
            if S & (1 << i):
                beta[S] -= beta[S ^ (1 << i)]
    g = [0]*4
    for S in range(32):
        if not (S & (S << 1)):
            g[S.bit_count()] += beta[63 ^ S]
    mu = sum((-1)**int(m).bit_count() for m in masks[r == 7])
    assert g[0] == -mu
    print("sample", (u, v), "flats by rank", tuple(map(len, F)), "gamma", g)
    return sp.Matrix(g)

A = sample(0, 0)
B = sample(1, 0) - A
C = sample(0, 1) - A
D = sample(1, 1) - A - B - C
basis = [A, B, C, D]
print("A,B,C,D (ascending t powers):", [list(p) for p in basis])
assert sample(2, 2) == A + 2*B + 2*C + 4*D

u, v, t = sp.symbols("u v t")
coeff = A + u*B + v*C + u*v*D
G = sum(coeff[i]*t**i for i in range(4))
disc = sp.Poly(sp.discriminant(G, t), u, v)
evaluate = sp.lambdify((u, v), disc.as_expr(), "math")
grid = [(evaluate(i, j), i, j) for i, j in product(range(33), repeat=2)]
print("grid minimum (discriminant,u,v):", min(grid),
      "nonpositive count:", sum(d <= 0 for d, i, j in grid))
print("discriminant bidegree, term count, coefficient range, constant:",
      disc.degree_list(), len(disc.terms()), (min(disc.coeffs()), max(disc.coeffs())),
      disc.eval({u: 0, v: 0}))
print("leading gamma coefficient:", coeff[3])
for k in range(-7, 5):
    q = -Fraction(2)**k
    vals = [sum(int(p[i])*q**i for i in range(4)) for p in basis]
    if min(vals) > 0 or max(vals) < 0:
        print("common cut", str(q), "denominator-cleared A,B,C,D:",
              [int(y*q.denominator**3) for y in vals])
```
