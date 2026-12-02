import json
from fractions import Fraction


# Write A_d for the complete-graph count and C_d for the cross-polytope
# count. For a zero-sum lattice vector, let T be its total positive mass.
# Its minimum dilation in the complete graph is T: match positive units
# to negative units and use one edge per match.
#
# After removing a matching, direct transport still works unless a removed
# pair has combined absolute mass > T. Indeed, each positive site forbids
# at most its mate, and two distinct positive sites together can reach
# every negative site. These are precisely the unit-matching Hall tests.
# At most one pair can exceed T, since the total absolute mass is 2T.
#
# For that pair, let a,b be the positive and negative masses outside it.
# Its two entries, up to orientation, must be b+e and -(a+e), with e>0.
# The minimum dilation is T+e: every allowed edge meets the pair at most
# once, and the bound is attained by routing the e leftover units through
# a third vertex. Thus this vector is lost at dilations T,...,T+e-1.
# Summing over the d-1 outside coordinates, e, and the two orientations,
# the lost Ehrhart series per pair is
#   2 ((1+t)/(1-t))^(d-1) sum_{e>=1} t^e (1-t^e)/(1-t)
#   = 2t(1+t)^(d-2)/(1-t)^(d+1).
# By Example 3.3 this is the series of (C_d-C_{d-2})/2. Consequently
# H = A_d - (m/2)(C_d-C_{d-2}), exactly.


def jet(d, p, y):
    """Value and first two y-derivatives after rotation by i^(-d)."""
    # Examples 3.3 and 3.5: p=1 gives C, p=2 gives A.
    prev, cur = (0, 0, 0), (1, 0, 0)
    for j in range(1, d + 1):
        a, b, den = 2 * (2*j - 1)**(p - 1), (j - 1)**p, j**p
        nxt = tuple(
            (a * (y * cur[k] + (k * cur[k-1] if k else 0))
             - b * prev[k]) / den
            for k in range(3)
        )
        prev, cur = cur, nxt
    return cur


# Scale selection (not needed for the certificate): at y=0 the unrotated
# even-degree values are B^p, B=binom(d,d/2)/2^d ~ sqrt(2/(pi*d)).
# To see the two frequencies, divide the unrotated degree-j value by
# [Gamma((j+1)/2)/(sqrt(pi)*Gamma(1+j/2))]^p. The recurrence becomes
# v_j = v_{j-2} + i*y*(2^p/j + O(j^-2))*v_{j-1}.
# Pairing steps j=2l-1,2l couples the even and odd components by
# i*y*2^(p-1)/l times the swapped components to first order. Summing
# at y=t/log(d) gives even component cos(2^(p-1)*t) in the limit.
# Also d*(C_d-C_{d-2}) = 2*i*y*C_{d-1}-C_{d-2} before rotation.
# Hence the missing-edge term relative to B^2 has limiting amplitude
# m/(2*d*B) -> sqrt(2*pi), strictly between 1 and 4 as required.

n = 16
d, m = n*n, 4*n
y = Fraction(2, 5)
A, C, C2 = jet(d, 2, y), jet(d, 1, y), jet(d-2, 1, y)

# i^(-d) C_{d-2} is MINUS the degree-(d-2) rotated polynomial.
F, F1, F2 = (a - Fraction(m, 2)*(c + h) for a, c, h in zip(A, C, C2))
laguerre = F1*F1 - F*F2

print(json.dumps({
    "violates": laguerre < 0,
    "parameters": f"n={n}, d={d}, missing_edges={m}, y={y}",
    "value": f"F'(y)^2-F(y)*F''(y) = {laguerre}",
    "construction": (
        f"On vertices 0 through {d}, take every edge except "
        f"{{2j,2j+1}} for 0 <= j < {m}. Take the convex hull of both "
        "signed differences of standard basis vectors for each edge. "
        "For the lower-degree graph in (ii), delete vertex 0."
    )
}))
