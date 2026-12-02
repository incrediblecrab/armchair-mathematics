import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, symbols


def points(q):
    return 1 + q + q**2 + q**3 + q**4


def gamma(q, n):
    # Every ambient subspace of dimension >= 2 is still spanned:
    # each of its lines contains at least two retained points.
    @lru_cache(None)
    def gaussian(d, k):
        if k == 0 or k == d:
            return 1
        return gaussian(d - 1, k - 1) + q**k * gaussian(d - 1, k)

    flags = []
    for mask in range(16):
        count, prev = 1, 0
        for j in range(1, 5):
            if mask & (1 << (j - 1)):
                count *= n if j == 1 else gaussian(5 - prev, j - prev)
                prev = j
        flags.append(count)

    # Subset Mobius inversion: flag f-vector -> flag h-vector.
    h = flags.copy()
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]

    # Theorem 4.9: complements of stable subsets of {1,2,3}.
    return h[15], h[14] + h[13] + h[11], h[10]


z = symbols("q")
N = points(z)
A, B, C = gamma(z, N)
A1, B1, C1 = gamma(z, N + 1)  # formal evaluation to extract slopes
a, b = A1 - A, B1 - B
assert C1 == C


def positive_for_positive_q(expr):
    coeffs = Poly(expr, z).all_coeffs()
    return all(v >= 0 for v in coeffs) and any(v > 0 for v in coeffs)


# At n=N+d the coefficients are A+a*d, B+b*d, C, since each
# flag count is affine in n. Completing the square gives
# b^2*Delta = (b*(B+b*d)-2*a*C)^2 + 4*C*(a*b*B-b^2*A-a^2*C).
margin = a*b*B - b*b*A - a*a*C
assert positive_for_positive_q(C) and positive_for_positive_q(margin)

q = 65537
A, B, C, a, b = (int(Poly(v, z).eval(q)) for v in (A, B, C, a, b))
N = points(q)
assert a > 0 and b > 0

# Retain the union of the five coordinate hyperplanes. A line outside
# that union meets them in at least two distinct points, since no point
# belongs to all five. Any additional points may therefore be chosen.
minimum = N - (q - 1)**4


def clamp(n):
    return min(N, max(minimum, n))


def collision_ratio(n):
    d = n - N
    return Fraction(4*C*(A + a*d), (B + b*d)**2)


# The derivative of the ratio has the sign of a*B-2*b*A-a*b*d.
floor_peak = N + (a*B - 2*b*A) // (a*b)
n = max((clamp(floor_peak), clamp(floor_peak + 1)), key=collision_ratio)
G0, G1, G2 = gamma(q, n)
delta = G1**2 - 4*G0*G2

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={q}, retained_points={n}",
    "value": f"gamma=({G0},{G1},{G2}); B^2-4AC={delta}",
    "construction": (
        f"Over F_{q}, normalize each projective point of F_{q}^5 so its "
        "first nonzero coordinate is 1. Take every point with a zero "
        f"coordinate, then the lexicographically first {n - minimum} "
        f"remaining points using residues 0,...,{q-1}. "
        "Use these vectors as columns of the represented matroid."
    )
}))
