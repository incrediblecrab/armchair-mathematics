import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, expand, symbols

q, m = symbols("q m")


@lru_cache(None)
def gaussian(d, k):
    if k == 0 or k == d:
        return 1
    return expand(gaussian(d - 1, k - 1) + q**k * gaussian(d - 1, k))


def flags(d, ranks):
    count = 1
    for j in reversed(ranks):
        count *= gaussian(d, j)
        d = j
    return count


# Retain the union of the five coordinate hyperplanes, then add points.
# Any line not contained in a coordinate hyperplane meets their union at
# least twice: a single common intersection would have all coordinates zero.
# Thus every subspace of dimension >= 2 is spanned by its retained points.
S = gaussian(4, 1)
n = S + m
h = []
for mask in range(16):
    ranks = [j for j in range(1, 5) if mask & (1 << (j - 1))]
    if 1 in ranks:
        # Choose a retained point, then a flag in its 4-dimensional quotient.
        h.append(n * flags(4, [j - 1 for j in ranks[1:]]))
    else:
        h.append(flags(5, ranks))

# Boolean inclusion-exclusion converts flag counts to the flag h-vector.
for bit in (1, 2, 4, 8):
    for mask in range(16):
        if mask & bit:
            h[mask] -= h[mask ^ bit]

# Theorem 4.9: the stable subsets of {1,2,3} are the empty set,
# the three singletons, and {1,3}. Use their complements in {1,2,3,4}.
A = expand(h[15])
B = expand(h[14] + h[13] + h[11])
C = expand(h[10])
k, d = B.coeff(m), B.subs(m, 0)
assert A == q**6 * m and expand(B - k*m - d) == 0
assert expand(C - q**2 * S**2) == 0

# B^2 - 8AC = (k*m - d)^2 + 4*m*(k*d - 2*q^6*C).
# The coefficient check proves strict positivity for every q > 0, m > 0.
gap = Poly(k*d - 2*q**6*C, q)
assert not gap.is_zero and all(c >= 0 for c in gap.all_coeffs())

Q = 65537  # prime
s, K, D, c = (int(f.subs(q, Q)) for f in (S, k, d, C))
# There are S + Q^4 points, of which (Q-1)^4 have no zero coordinate.
lo, hi = Q**4 - (Q - 1)**4, Q**4
assert 0 < lo <= hi and K > 0 and D > 0


def ratio(t):
    return Fraction((K*t + D)**2, 4 * Q**6 * t * c)


# The ratio decreases up to m=D/K and increases thereafter.
floor_opt = D // K
t = min((max(lo, min(hi, j)) for j in (floor_opt, floor_opt + 1)), key=ratio)
a, b = Q**6 * t, K*t + D
delta = b*b - 4*a*c

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}, retained points n={s + t}",
    "value": f"gamma=({a},{b},{c}); B^2-4AC={delta}; B^2/(4AC)={ratio(t)}",
    "construction": (
        f"In F_{Q}^5 normalize each projective point's first nonzero entry "
        f"to 1. Keep all points having a zero coordinate, then add the first "
        f"{t - lo} remaining points in lexicographic order on residues "
        f"0,...,{Q - 1}. Take the column matroid over F_{Q}."
    ),
}))
