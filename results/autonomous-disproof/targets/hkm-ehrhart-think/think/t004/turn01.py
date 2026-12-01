from fractions import Fraction
import json


def jets(d, t, cross):
    """Value and first two derivatives of each rotated polynomial at t."""
    # Examples 3.3 and 3.5, substituting s=-1/2+it and dividing by i^j.
    J = [(1, 0, 0), (2*t, 2, 0)]
    for j in range(2, d + 1):
        if cross:
            a, b, den = 2, j - 1, j
        else:
            a, b, den = 2*(2*j - 1), (j - 1)**2, j*j
        v, w, z = J[-1]
        times_t = (t*v, v + t*w, 2*w + t*z)
        J.append(tuple((a*x - b*y) / den for x, y in zip(times_t, J[-2])))
    return J


# Write A_d for the complete-graph polynomial and C_d for the cross-polytope
# polynomial. We derive the deletion correction directly from lattice points.
#
# For an integer vector of sum zero, let p be its positive mass and L_i its
# absolute mass on deleted pair i. The least dilation containing it is
# max(p, max_i L_i): each quantity is a lower bound on edge transport cost.
# For the reverse bound, match positive units to negative units minimizing
# transfers within deleted pairs. If such a transfer occurs in pair i, no
# transfer can be wholly outside i (swap their destinations to improve).
# Thus exactly L_i-p transfers need a two-edge route; all others cost one.
#
# At dilation s the complete graph allows p<=s. At most one L_i can exceed s,
# since total absolute mass is 2p. For a specified violating pair its entries
# have opposite signs. Once their orientation, p, and the outside vector are
# fixed, the entries are forced. The outside vector can be any integer vector
# of dimension d-1 and norm at most 2p-s-1; this bound is strictly below p.
# The lost count per pair is therefore 2 sum_{p<=s} C_{d-1}(2p-s-1), with
# negative arguments counted as zero. Its series is
#   2z/(1-z^2) * HS(C_{d-1}) = (HS(C_d) - HS(C_{d-2}))/2.
# Hence H = A_d - m(C_d-C_{d-2})/2. Rotation changes the minus inside
# parentheses to a plus, because the two degrees differ by two.

n = 16
d, m = n*n, 3*n
t = Fraction(2, 5)
A = jets(d, t, cross=False)[d]
C = jets(d, t, cross=True)
f, fp, fpp = (a - Fraction(m, 2)*(c + e)
              for a, c, e in zip(A, C[d], C[d-2]))

# For real roots r, (F'^2-F F'')/F^2 = sum_r 1/(t-r)^2 off the
# roots, and at a root the numerator is already a square.
W = fp*fp - f*fpp
print(json.dumps({
    "violates": W < 0,
    "parameters": f"n={n}, d=n^2={d}, m=3n={m}, t={t}",
    "value": f"F'(t)^2 - F(t)*F''(t) = {W}",
    "construction": (
        f"On vertices 0 through {d}, include every unordered edge except "
        f"{{2j,2j+1}} for 0 <= j < {m}. Use both signs of e_v-e_w for "
        "each included edge. For the comparison in (ii), remove vertex 0."
    )
}))
