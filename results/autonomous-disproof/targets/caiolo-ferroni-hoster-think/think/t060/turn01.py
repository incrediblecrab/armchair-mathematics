import json
from math import prod
from sympy import Poly, ZZ, expand, symbols

q = symbols("q")
rank = 5

# G[d][j] counts j-dimensional subspaces of a d-dimensional space.
G = [[1]]
for d in range(1, rank + 1):
    row = G[-1]
    G.append([1] + [expand(row[j - 1] + q**j * row[j])
                     for j in range(1, d)] + [1])

def dual_chow_at(x):
    # Every rank-j interval is a subspace lattice. Its Mobius numbers
    # are (-1)^i q^binom(i,2), so chi_rev = product_{i<j}(1-q^i*x).
    # Cancel 1-x before evaluation, including when x=1.
    reduced = [0] + [
        (-1)**(j - 1) * prod(1 - q**i * x for i in range(1, j))
        for j in range(1, rank + 1)
    ]
    # Incidence inversion H* = -(reduced kernel)^(-1), grouped by rank.
    h = [1]
    for d in range(1, rank + 1):
        h.append(expand(sum(G[d][j] * reduced[j] * h[d - j]
                            for j in range(1, d + 1))))
    return h[rank]

A = dual_chow_at(0)
C = dual_chow_at(-1)
B = expand((dual_chow_at(1) - 16*A - C) / 4)

def poly(expr):
    return Poly(expr, q, domain=ZZ)

# A nonzero polynomial with nonnegative coefficients is positive at q>0.
gap = poly(B**2 - 9*A*C)
assert not gap.is_zero and all(v >= 0 for v in gap.all_coeffs())
assert [(poly(p).degree(), poly(p).LC()) for p in (A, B, C)] == [
    (10, 1), (9, 3), (8, 1)
]

size = 2**32
a, b, c = (int(poly(p).eval(size)) for p in (A, B, C))
delta = b*b - 4*a*c
print(json.dumps({
    "violates": delta < 0,
    "parameters": "rank=5, q=2^32",
    "value": f"A={a}; B={b}; C={c}; B^2-4AC={delta}",
    "construction": "All one-dimensional subspaces of GF(2^32)^5; "
                    "the rank of a set is the dimension of its linear span."
}))
