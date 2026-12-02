from fractions import Fraction
from itertools import combinations
from math import prod
import json

q = 65537  # prime
h = 1 + q + q**2 + q**3
N = h + q**4  # number of projective points

# Keep the union of the five coordinate hyperplanes, then add points.
# Every projective line is either contained in one of these hyperplanes
# or meets them in at least two distinct points: no point belongs to all five.
# Thus every subspace of vector dimension >= 2 is still spanned by its
# retained points. Only the rank-one flats change.
mandatory = N - (q - 1)**4

def gaussian(u, v):
    return (prod(q**i - 1 for i in range(u - v + 1, u + 1))
            // prod(q**i - 1 for i in range(1, v + 1)))

def beta(ranks, n):
    """Flag h-number by inclusion-exclusion on the specified ranks."""
    total = 0
    for k in range(len(ranks) + 1):
        for sub in combinations(ranks, k):
            flags, upper = 1, 5
            for lower in reversed(sub):
                flags *= gaussian(upper, lower)
                upper = lower
            if 1 in sub:
                # The full projective geometry has equally many such
                # flags through each point, and exactly n points remain.
                flags = (flags // N) * n
            total += (-1)**(len(ranks) - k) * flags
    return total

# By Theorem 4.9 the three gamma coefficients are the flag sums used
# below. Expanding those Gaussian-binomial sums with m = n-h gives
# A = q^6 m, B = b m + d, C = q^2 h^2.
b = q**2 * (2*h + q**2 - 1)
d = q**4 * (q**5 + 2*q**4 + 3*q**3 + 4*q**2 + 2*q + 2)

# B^2/(4AC) >= bd/(q^6 C) > 2, since b >= 2q^2 h and d > q^6 h.
# Its continuous minimum is at m=d/b. Only the two neighboring
# integers, clipped to the feasible interval, can minimize it.
def feasible(m):
    return max(mandatory - h, min(N - h, m))

m0 = d // b
m = min((feasible(m0), feasible(m0 + 1)),
        key=lambda u: Fraction((b*u + d)**2, u))
n = h + m

# Compute the certificate directly from the flag definition.
A = beta((1, 2, 3, 4), n)
B = sum(beta(ranks, n) for ranks in ((2, 3, 4), (1, 3, 4), (1, 2, 4)))
C = beta((2, 4), n)
assert (A, B, C) == (q**6 * m, b*m + d, q**2 * h**2)
delta = B*B - 4*A*C

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={q}, retained_points={n}",
    "value": (f"A={A}, B={B}, C={C}, B^2-4AC={delta}, "
              f"B^2/(4AC)={Fraction(B*B, 4*A*C)}"),
    "construction": (
        f"Use the vectors in F_{q}^5 whose first nonzero coordinate is 1. "
        f"Keep all vectors having a zero coordinate, then the first "
        f"{n - mandatory} vectors with no zero coordinate in lexicographic "
        f"order on residues 0,...,{q-1}. Independence is linear "
        f"independence over F_{q}."
    )
}))
