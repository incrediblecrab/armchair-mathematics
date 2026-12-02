import json
from math import factorial

# Write A_d for the complete-graph polynomial and C_d for the cross-polytope
# polynomial. We derive H = A_d - q*(C_d - C_{d-2})/2 for q missing edges.
#
# A zero-sum lattice vector with positive mass p is in mP for the complete
# graph iff p <= m: transport its positive mass to its negative coordinates.
# For a deleted matching we additionally need |x_i|+|x_j| <= m on each
# missing pair. This is necessary since each allowed edge meets a pair at
# most once. For sufficiency, direct transport at cost p works unless an
# opposite-sign missing pair has magnitudes a+b > p: by the capacitated
# Hall condition, only a singleton source can lack access to a sink.
# For that unique overloaded pair, match all outside mass directly and
# route the excess a+b-p through a third vertex, at total cost a+b.
#
# At p <= m two pairs cannot violate the bound m (total absolute mass is
# 2p). For one violating pair, fix its orientation and the other coordinates
# w, with L = ||w||_1. The two pair magnitudes are p minus the positive and
# negative masses of w, respectively. Thus (m+L)/2 < p <= m, giving
# ceil((m-L)/2) choices for L < m and none otherwise. Summing over w and
# both orientations, the deficit series in m is
#   2*((1+t)/(1-t))**(d-1) * t/((1-t)*(1-t*t)).
# By Example 3.3 this is exactly the series of (C_d - C_{d-2})/2.

q = 512
d = 2 * q
F = factorial(d)


def scaled(n, real_part, complete):
    """Gaussian integer: 8^n times (n!)^2 A_n(s) or n! C_n(s)."""
    # 8*(2*s+1) = real_part + 5i. Clear denominators in the dimension
    # recurrences of Examples 3.3 and 3.5; both start with 1, 2*s+1.
    prev, cur = (1, 0), (real_part, 5)
    for j in range(2, n + 1):
        m = 2*j - 1 if complete else 1
        b = 64 * (j - 1)**(4 if complete else 2)
        x, y = cur
        prev, cur = cur, (
            m * (real_part*x - 5*y) + b*prev[0],
            m * (5*x + real_part*y) + b*prev[1],
        )
    return cur


def squared_norm_numerator(real_part):
    a = scaled(d, real_part, True)
    c = scaled(d, real_part, False)
    b = scaled(d - 2, real_part, False)
    # Common denominator of real and imaginary parts: 2 * 8^d * (d!)^2.
    h = [2*a[j] - q*F*(c[j] - 64*d*(d-1)*b[j]) for j in (0, 1)]
    return h[0]**2 + h[1]**2


near = squared_norm_numerator(2)  # s = (-6+5i)/16
far = squared_norm_numerator(4)   # s = (-4+5i)/16
den = (2 * 8**d * F**2)**2


def sign(n):
    return (n > 0) - (n < 0)


print(json.dumps({
    "violates": far < near,
    "parameters": "q=512, d=1024; z_near=(-6+5i)/16, z_far=(-4+5i)/16",
    "value": (
        "sign(100000*|H(z)|^2-1) at (z_near,z_far) = "
        f"({sign(100000*near-den)},{sign(100000*far-den)})"
    ),
    "construction": (
        "Vertices 0 through 1024. Include every unordered pair except "
        "{2j,2j+1} for 0 <= j < 512. Take the convex hull of both signed "
        "basis differences for every included edge in Z^1025."
    ),
}))
