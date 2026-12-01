import json
from fractions import Fraction as Q

# Write A_d for the complete-graph polynomial and X_d for the
# d-dimensional cross-polytope polynomial. We first derive
#     H = A_d - (m/2)(X_d - X_{d-2}).
#
# A zero-sum lattice vector with total positive mass h costs h units
# of edge flow in the complete graph. Minimum flow cost is the gauge
# of the polytope, since its generators are both orientations of edges.
# After deleting a matching, direct transport still suffices unless
# a forbidden source/demand pair has masses p,q with p+q>h:
# these are exactly the singleton Hall inequalities, and any two
# sources together see all demands. At most one pair can violate.
# For that pair, route p+q-h units via a third vertex and the rest
# directly. This is optimal since each edge touches at most one of
# the pair, so the cost is at least p+q.
#
# Fix an orientation of one missing edge. If the remaining coordinates
# have positive/negative masses u,v, put w=u+v. The endpoint masses
# are p=h-u, q=h-v. For h=w+r, r>=1, the lost dilations are precisely
# w+r <= s < w+2r. Summing z^s over r and then over the d-1 remaining
# coordinates gives z/((1-z)(1-z^2)) * ((1+z)/(1-z))^(d-1).
# Multiply by 2m: the loss series is 2m*z*(1+z)^(d-2)/(1-z)^(d+1).
# By Example 3.3 this is (m/2) times the series of X_d - X_{d-2}.


def rotated_jets(d, t):
    """Value, first and second derivatives of i^(-j) E_j(-1/2+i*t)."""
    def advance(high, low, a, b, den):
        # New polynomial is (a*t*high - b*low)/den.
        v, p, q = high
        t_high = (t*v, v + t*p, 2*p + t*q)
        return tuple((a*u - b*w)/den for u, w in zip(t_high, low))

    a_prev = x_prev = (Q(1), Q(0), Q(0))
    a = x = (2*t, Q(2), Q(0))
    for j in range(2, d + 1):
        # Examples 3.5 and 3.3, respectively, after rotation.
        a_prev, a = a, advance(a, a_prev, 2*(2*j-1), (j-1)**2, j*j)
        x_two_back, x_prev, x = x_prev, x, advance(x, x_prev, 2, j-1, j)
    return a, x, x_two_back


# At t=0 before rotation, for even d, X_d=b=binom(d,d/2)/2^d,
# A_d=b^2, and the matching adds m*b/(2*(d-1)). This gives the
# amplitude ratio in the paragraph. The phase scales come from the
# nonalternating power ansatz j^lambda in the unrotated recurrences:
# lambda=-1+2it for A and lambda=-1/2+it for X.
n = 32
d, m = n*n, 3*n
t = Q(1, 3)
a, x, x2 = rotated_jets(d, t)

# Rotation changes the sign of the degree-(d-2) term relative to
# degree d. Here i^(-d)=1, so these are the jets of F itself.
f, fp, fpp = (
    aj - Q(m, 2)*(xj + yj) for aj, xj, yj in zip(a, x, x2)
)
assert f != 0
delta = fp*fp - f*fpp

# If all roots r were real, delta/f^2 would equal sum_r 1/(t-r)^2.
# Its exact floor is a compact certificate with the same negativity test.
certificate = delta // (f*f)
print(json.dumps({
    "violates": certificate < 0,
    "parameters": f"n={n}, d={d}, matching size={m}, t={t}",
    "value": f"floor((F'^2-F*F'')/F^2) = {certificate}",
    "construction": (
        f"On vertices 1 through {d+1}, take every edge except "
        f"{{2j-1,2j}} for 1<=j<={m}. The parts are those {m} pairs "
        f"and {d+1-2*m} singletons. For (ii), delete vertex 1."
    )
}))
