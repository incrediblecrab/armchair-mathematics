import json


# Write T for the positive mass of a zero-sum integer vector, and L_i
# for its l1 norm in part i. Membership in sP is equivalent to
# max(T, max_i L_i) <= s. Necessity holds on each edge vector.
# For sufficiency, match positive units to negative units in other parts.
# By Hall's theorem the deficiency is max(0, max_i L_i - T): sources
# meeting two parts see all sinks, and sources in part i see exactly
# the sinks outside i. Route each unmatched unit in two steps instead
# of one. This uses max(T, max_i L_i) edge vectors, and 0 is in P.
#
# The complete graph requires only T <= s. At most one part can violate
# L_i <= s, since sum_i L_i = 2T. For a violating pair its signs are
# opposite. Fix their order and T = s-j. The outside vector can be any
# integer vector of l1 norm <= s-2j-1: the two entries of the pair are
# then uniquely determined by the positive and negative totals T.
#
# Thus one pair removes a counting series equal to 2t/(1-t^2) times
# the Ehrhart series of the (N-2)-dimensional cross polytope. Using
# HS(C_d) = (1+t)^d/(1-t)^(d+1), this is (HS(C_d)-HS(C_{d-2}))/2
# for d=N-1. With N/2 pairs, 4H = 4A_d - N(C_d-C_{d-2}), where A_d
# is the complete-graph polynomial of Example 3.5.
#
# Parameter choice only (not used for certification): the leading terms
# of A_d and N(C_d-C_{d-2})/4 in the stated strip are respectively
# d^(2s)/Gamma(1+s)^2 and s*(2d)^s/(2*Gamma(1+s)). The farther dyadic
# point is near their cancellation equation (d/2)^s = s*Gamma(1+s)/2.


def scaled_values(d, a, b, q, complete):
    """Degrees d and d-2, each scaled by (j!)^2 q^j, at 2s+1=(a+bi)/q."""
    older, prev, cur = (0, 0), (1, 0), (a, b)
    for j in range(2, d + 1):
        # Examples 3.3 and 3.5 after clearing denominators.
        if complete:
            m, k = 2*j - 1, q*q*(j-1)**4
        else:
            m, k = j, q*q*j*(j-1)**3
        x, y = cur
        nxt = (m*(a*x - b*y) + k*prev[0],
               m*(b*x + a*y) + k*prev[1])
        older, prev, cur = prev, cur, nxt
    return cur, older


def norm_squared(n, a, b, q):
    d = n - 1
    A, _ = scaled_values(d, a, b, q, complete=True)
    C, B = scaled_values(d, a, b, q, complete=False)
    lift = (q*d*(d-1))**2  # convert the degree d-2 scale to degree d
    h = [4*A[i] - n*(C[i] - lift*B[i]) for i in range(2)]
    return h[0]**2 + h[1]**2


n = 4096
# Same integer scale at both points, so it cancels in the ratio.
near = norm_squared(n, 12, 17, 32)  # s = -5/16 + 17i/64
far = norm_squared(n, 18, 17, 32)   # s = -7/32 + 17i/64
certificate = (2**20 * far) // near

print(json.dumps({
    "violates": certificate < 2**20,
    "parameters": "N=4096, r=2048, d=4095",
    "value": f"floor(2^20 * |H(-7/32+17i/64)/H(-5/16+17i/64)|^2) = {certificate}",
    "construction": "Vertices 0..4095; join u<v iff u//2 != v//2. "
                    "Take the convex hull of both signed edge differences "
                    "in Z^4096. For clause (ii), delete vertex 0."
}))
