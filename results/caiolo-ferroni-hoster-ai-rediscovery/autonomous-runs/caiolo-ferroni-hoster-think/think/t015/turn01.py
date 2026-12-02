import json
from fractions import Fraction
from math import prod

q = 65537
T = q**3 + q**2 + q + 1
N = q**4 + T

# Keep the five coordinate hyperplanes, then add points in lexicographic
# order. A line not contained in any of the five meets them in at least
# two distinct points, since the five have no common projective point.
min_n = N - (q - 1)**4


def gaussian(r, d):
    return (prod(q**(r - i) - 1 for i in range(d))
            // prod(q**(d - i) - 1 for i in range(d)))


def gamma(n):
    h = []
    for mask in range(16):
        # If rank 1 is selected, fix one retained point and count the
        # remaining subspaces in its quotient. Otherwise none were lost.
        point = mask & 1
        count = n if point else 1
        r = 5 - point
        for d in (4, 3, 2):
            if mask & (1 << (d - 1)):
                count *= gaussian(r, d - point)
                r = d - point
        h.append(count)

    # Subset inversion: flag f-vector -> flag h-vector.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]

    # Theorem 4.9: omit {}, one of {1},{2},{3}, or {1,3}.
    return h[15], h[14] + h[13] + h[11], h[10]


# The flag sums simplify, with u=n-T, to
# A=q^6*u, B=k+s*u, C=(q*T)^2. In particular s>=2*q^2*T and
# k>=q^6*T, so B^2 >= 4*k*s*u >= 8*A*C for every allowed n.
s = q**2 * (2*T + q**2 - 1)
k = q**4 * (q**5 + 2*q**4 + 3*q**3 + 4*q**2 + 2*q + 2)

# Minimizing D/B^2 is equivalent to minimizing s^2*u + k^2/u.
# Its forward difference changes sign when s^2*u*(u+1) reaches k^2.
u = k // s
if s*s*u*(u + 1) < k*k:
    u += 1
n = max(min_n, min(N, T + u))

A, B, C = gamma(n)
assert (A, B, C) == (q**6 * (n - T), k + s*(n - T), (q*T)**2)
D = B*B - 4*A*C

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={q}, retained_points={n}",
    "value": f"A={A}; B={B}; C={C}; D={D}; D/B^2={Fraction(D, B*B)}",
    "construction": (
        f"Column matroid over GF({q}). Represent each point of PG(4,{q}) "
        "by its unique 5-vector with first nonzero coordinate 1. Keep all "
        "vectors having a zero coordinate, then add the lexicographically "
        f"smallest remaining vectors until there are {n} columns, ordering "
        f"field elements by their residues 0 through {q-1}."
    )
}))
