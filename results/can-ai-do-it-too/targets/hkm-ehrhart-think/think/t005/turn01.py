import json
from math import factorial

# Write A_d and C_d for the complete-graph and cross-polytope
# Ehrhart polynomials in dimension d. We first justify the formula
# H = A_d - (m/2)(C_d - C_{d-2}) directly by lattice counting.
#
# For a zero-sum integer vector let M be its total positive mass.
# Membership in dilation s requires M <= s and L <= s for the
# absolute mass L on each deleted pair: every generator obeys both.
# These conditions suffice. If all L <= M, match the M positive
# units to negative units avoiding partners (Hall's condition:
# one source lacks at most its partner, two distinct sources
# together reach every sink). If L > M, that pair is unique.
# Match all outside units directly to or from the pair; route the
# remaining L-M units between partners via a third vertex. This
# costs M+(L-M) = L generators. Zero fills any unused budget.
#
# Thus the excluded caps L > s in the complete-graph count are
# disjoint. Fix the outside coordinates, of absolute mass l < s.
# For either orientation of the pair, its two entries are fixed
# by M, and L = 2M-l > s gives ceil((s-l)/2) choices of M <= s.
# The outside coordinates have l-series ((1+z)/(1-z))^(d-1).
# Multiplying by 2z/((1-z)(1-z^2)) gives the cap series
# 2z(1+z)^(d-2)/(1-z)^(d+1), half the series of C_d - C_{d-2}.
#
# In particular, with B = binom(d,d/2)/2^d for even d, the values
# at the center are A_d(-1/2) = B^2 and one edge adds B/(2(d-1)).
# This gives the amplitude ratio used to choose m, not a root test.


def jets(d, r, p, q):
    """Return value and first two derivatives at p, for degrees d and d-2.

    For P_j = C_j (r=1) or A_j (r=2), the integer polynomial used is
    U_j(x) = q^j (j!)^r i^(-j) P_j(-1/2 + i*x/q).
    The recurrences in Examples 3.3 and 3.5 then have no denominators.
    """
    prev, cur = (0, 0, 0), (1, 0, 0)
    for j in range(1, d + 1):
        a = 2 if r == 1 else 2 * (2*j - 1)
        b = q*q * (j - 1)**(2*r)
        v, w, h = cur
        lag, prev, cur = prev, cur, (
            a*p*v - b*prev[0],
            a*(v + p*w) - b*prev[1],
            a*(2*w + p*h) - b*prev[2],
        )
    return cur, lag


n = 64
d, m = n*n, 3*n
p, q = 5, 16

A, _ = jets(d, 2, p, q)
C, C2 = jets(d, 1, p, q)

# Jet of 2 q^d (d!)^2 i^(-d) F(x/q). The two C jets ADD inside
# the correction because their rotation factors differ by i^2.
scale = m * factorial(d)
lift = q*q*d*(d - 1)
v, w, h = (
    2*a - scale*(c + lift*e) for a, c, e in zip(A, C, C2)
)

# At a nonroot of a real-rooted F, (F'^2-F F'')/F^2 is a sum
# of inverse squares. Its exact floor is a compact sign certificate.
assert v != 0
margin = (q*q*(w*w - v*h)) // (v*v)
print(json.dumps({
    "violates": margin < 0,
    "parameters": f"n={n}, d=n^2={d}, m=3n={m}, t={p}/{q}",
    "value": f"floor((F'^2-F F'')/F^2) = {margin}",
    "construction": (
        f"Vertices 0 through {d}; all edges except {{2j,2j+1}} "
        f"for 0 <= j < {m}. Each deleted pair is a part; all other "
        "parts are singletons. Take the convex hull of both signed "
        "coordinate differences for each retained edge in Z^(d+1)."
    ),
}))
