import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, symbols

z = symbols("q")
Q = Poly(z, z, domain="ZZ")
ONE = Q**0


@lru_cache(None)
def gauss(d, j):
    """Number of j-dimensional subspaces of a d-dimensional vector space."""
    if j == 0 or j == d:
        return ONE
    return gauss(d - 1, j - 1) + Q**j * gauss(d - 1, j)


def gamma(n):
    # Every line is spanned, so every subspace of dimension >= 2 is
    # spanned. Only rank-one flats differ from the full subspace lattice.
    h = []
    for mask in range(16):
        count, last = ONE, 0
        for j in range(1, 5):
            if mask & (1 << (j - 1)):
                count *= n if j == 1 else gauss(5 - last, j - last)
                last = j
        h.append(count)

    # Subset Mobius inversion takes flag f to flag h.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]

    # Theorem 4.9: stable subsets of {1,2,3}, grouped by size,
    # contribute the flag h-entry indexed by their complement in {1,2,3,4}.
    return h[15], h[14] + h[13] + h[11], h[10]


# Each flag count is affine in n. Interpolate symbolically at K and K+1;
# these interpolation points need not themselves be feasible restrictions.
K = gauss(4, 1)
a0, d, c = gamma(K)
a, b_plus_d, c1 = gamma(K + ONE)
b = b_plus_d - d
assert a0.is_zero and a == Q**6 and c1 == c

# With m = n-K, (A,B,C) = (a*m,b*m+d,c). Hence
# B^2 - 8*A*C = (b*m-d)^2 + 4*m*(b*d-2*a*c).
excess = b*d - 2*a*c
assert excess.LC() > 0 and min(excess.all_coeffs()) >= 0

q = 65537  # prime
def at(poly):
    return int(poly.eval(q))

a, b, c, d, k = map(at, (a, b, c, d, K))
total = at(gauss(5, 1))

# Keep all coordinate hyperplanes. A line not contained in one meets
# them in at least two distinct points: they have no common point.
# The remaining projective points normalize to (1,u,v,w,t), all nonzero.
lo = total - (q - 1)**4 - k
hi = total - k
assert 0 < lo <= hi

def ratio(m):
    return Fraction((b*m + d)**2, 4*a*m*c)

# The continuous ratio decreases up to m=d/b and increases thereafter.
floor_m = d // b
m = min((max(lo, min(hi, i)) for i in (floor_m, floor_m + 1)), key=ratio)
n = k + m
A, B, C = a*m, b*m + d, c
delta = B*B - 4*A*C

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"q={q}, rank=5, retained points={n}",
    "value": f"gamma=(A,B,C)={(A, B, C)}; B^2-4AC={delta}; B^2/(4AC)={ratio(m)}",
    "construction": (
        f"In F_{q}^5 take one vector per projective point, normalized so its "
        "first nonzero coordinate is 1. Keep all such vectors with a zero "
        "coordinate. Add the remaining vectors in lexicographic order using "
        f"residues 0 through {q-1}, stopping at {n} total vectors. "
        "Take the column matroid over this field."
    )
}))
