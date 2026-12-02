import json
from math import factorial

"""
Let A_d and C_d be the complete-graph and cross-polytope Ehrhart
polynomials in dimension d (Examples 3.5 and 3.3).

Deleting a matching from the complete graph creates disjoint caps.
Indeed, for a zero-sum lattice vector let m be its positive mass.
Membership in sP requires m <= s and absolute mass <= s on each
deleted pair: each allowed edge vector satisfies both bounds at s=1.
These bounds suffice. In shipping the m positive units to the negative
coordinates, a Hall deficit for direct shipments can only come from
one supply vertex, since two distinct supply vertices together see
every demand vertex. For opposite partners of masses p,q the deficit
is max(0,p+q-m); those units take two edges via a third vertex.
Thus total shipping cost is at most s under the stated bounds.

For m <= s two pairs cannot violate the bound, since total absolute
mass is 2m. Fix one violating pair and its orientation. If the outside
coordinates have absolute mass L, the two partner magnitudes are
determined by m, and sum to 2m-L. Thus for L <= s there are
ceil((s-L)/2) choices of m, and for L > s none. Summing over the
outside coordinates and both orientations gives the cap series
    ((1+t)/(1-t))^(d-1) * 2t/((1-t)^2*(1+t)).
By Example 3.3 this is exactly half the series for B_d = C_d-C_{d-2}.
Consequently H = A_d - (number of deleted pairs)*B_d/2.

For the growth estimate only, the dimension generating functions for
A_d(z) and B_d(z) are respectively
    (1-u)^(-2z-1) * sum_{j>=0} binom(z,j)^2 u^(2j),
    (1+u)^(z+1) * (1-u)^(-z)
(take B_0=1, B_1=2z+1). At u=1 the binomial sum is
Gamma(1+2z)/Gamma(1+z)^2; u=-1 gives lower-order terms in the strip
used above. The certificate below uses only integer recurrences.
"""

Q = 24


def scaled_norm_squared(pairs, r):
    # Q*(2z+1) = r+15i. Scale both degree-n polynomials by Q^n*(n!)^2.
    def step(prev, older, k, h):
        x, y = prev
        u, v = older
        return (k * (r*x - 15*y) + h*u, k * (15*x + r*y) + h*v)

    a0 = b0 = (1, 0)
    a = b = (r, 15)
    for n in range(2, 2*pairs):
        # n^2 A_n = (2n-1)(2z+1) A_{n-1} + (n-1)^2 A_{n-2}
        # n B_n = (2z+1) B_{n-1} + (n-3) B_{n-2}
        h = Q**2 * (n-1)**2
        a0, a = a, step(a, a0, 2*n-1, h * (n-1)**2)
        b0, b = b, step(b, b0, n, h * n * (n-3))

    x = 2*a[0] - pairs*b[0]
    y = 2*a[1] - pairs*b[1]
    return x*x + y*y


pairs = 512
d = 2*pairs - 1
left = scaled_norm_squared(pairs, 8)    # z1 = -1/3 + 5i/16
right = scaled_norm_squared(pairs, 12)  # z2 = -1/4 + 5i/16
den = (2 * Q**d * factorial(d)**2)**2


def sign(n):
    return (n > 0) - (n < 0)


print(json.dumps({
    "violates": left > right,
    "parameters": "512 parts of size 2; z1=-1/3+5i/16, z2=-1/4+5i/16",
    "value": (
        "signs of 40000*|H(z)|^2-1 at z1,z2: "
        f"{sign(40000*left-den):+d}, {sign(40000*right-den):+d}; "
        "floors of 10^6*|H(z)|^2: "
        f"{10**6*left//den}, {10**6*right//den}"
    ),
    "construction": (
        "Vertices 0,...,1023, with parts {2j,2j+1} for 0<=j<512. "
        "P is the convex hull of e_u-e_v for all ordered pairs with "
        "u//2 != v//2, in the standard integer lattice."
    )
}))
