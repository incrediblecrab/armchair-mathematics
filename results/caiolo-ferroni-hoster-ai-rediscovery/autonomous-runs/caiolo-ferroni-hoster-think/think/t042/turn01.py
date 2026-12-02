import json
from fractions import Fraction
from functools import lru_cache

import sympy as sp

q, s = sp.symbols("q s")


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return sp.Integer(1)
    return sp.expand(gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k))


# Retain the union of the five coordinate hyperplanes, then add points.
# A line not contained in a coordinate hyperplane meets each in a point.
# These cannot all be the same point: all five hyperplanes have empty
# projective intersection. Thus every line, and hence every subspace
# of vector dimension >= 2, is spanned by its retained points.
offset = gaussian(4, 1)
retained = offset + s


@lru_cache(None)
def flag_f(mask):
    count = sp.Integer(1)
    lower = 0
    for rank in range(1, 5):
        if mask & (1 << (rank - 1)):
            # Above a fixed flat, count subspaces in its vector quotient.
            count *= retained if rank == 1 else gaussian(5 - lower, rank - lower)
            lower = rank
    return count


def flag_h(mask):
    return sp.expand(sum(
        (-1)**bin(mask ^ sub).count("1") * flag_f(sub)
        for sub in range(16) if (sub & mask) == sub
    ))


# Theorem 4.9: omit a stable subset of {1,2,3} from the descent set.
a = flag_h(0b1111)
b = sum(flag_h(0b1111 ^ bit) for bit in (1, 2, 4))
c = flag_h(0b1010)  # omit ranks 1 and 3

A, B, C = a.coeff(s), b.coeff(s), b.subs(s, 0)
assert sp.expand(a - A*s) == sp.expand(b - B*s - C) == 0
assert not c.has(s)

# The retained set strictly contains a hyperplane, so s > 0.
# Discriminant = (B*s - C)^2 + 4*s*(B*C - A*c).
# Certify the sign as a polynomial identity/inequality for every prime q.
for expr in (A, B, C, c, B*C - A*c):
    coeffs = sp.Poly(expr, q).all_coeffs()
    assert min(coeffs) >= 0 and max(coeffs) > 0

Q = 65537
A, B, C, c, offset = (
    int(expr.subs(q, Q)) for expr in (A, B, C, c, offset)
)
total = (Q**5 - 1) // (Q - 1)
seed = total - (Q - 1)**4  # complement: normalized tuples (1,*,*,*,*) all nonzero
lo, hi = seed - offset, total - offset
assert 0 < lo <= hi

# (B*s+C)^2/s decreases up to C/B, then increases. Only the two
# adjacent integers, clamped to the feasible interval, need comparison.
def ratio(k):
    return Fraction((B*k + C)**2, 4*A*k*c)


k = min(
    (max(lo, min(hi, j)) for j in (C // B, C // B + 1)),
    key=ratio,
)
n = offset + k
a, b = A*k, B*k + C
delta = b*b - 4*a*c

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, prime q={Q}, retained points={n}",
    "value": f"gamma=(a,b,c)=({a},{b},{c}); b^2-4ac={delta}; b^2/(4ac)={ratio(k)}",
    "construction": (
        f"Vector matroid over F_{Q}. Normalize each nonzero 5-vector by making "
        "its first nonzero coordinate 1, taking each normalized vector once. "
        f"Keep all vectors with a zero coordinate, then the first {n - seed} "
        f"remaining vectors in lexicographic order on residues 0,...,{Q - 1}."
    ),
}))
