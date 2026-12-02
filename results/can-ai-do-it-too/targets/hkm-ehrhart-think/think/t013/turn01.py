import json

r = 1850
d = 2 * r - 1

# Let A_d be the complete-graph Ehrhart polynomial and C_d the
# d-dimensional cross-polytope polynomial. We derive the correction.
#
# For a sum-zero lattice vector let T be its total positive mass, and
# L_j its l1 norm in part j. Membership in mP is equivalent to
# T <= m and every L_j <= m. Necessity follows on the edge vectors.
# For sufficiency, if every L_j <= T, Hall's theorem matches positive
# units to negative units outside their part: sources from two different
# parts together see all sinks. If L_j > T, route L_j-T units within
# that part via a vertex outside it; the remaining units match directly
# between that part and its complement. This uses exactly L_j edges.
#
# Inside mP for the complete graph, at most one L_j can exceed m,
# since sum(L_j) = 2T <= 2m. For a specified bad pair its signs are
# opposite. Fix the outside coordinates, of l1 norm h < m. For each
# orientation the two entries are determined by T, and the bad values
# are exactly (m+h)/2 < T <= m. Thus the loss series per pair is
#   2 * ((1+t)/(1-t))^(d-1) * sum_{k>=1} ceil(k/2) t^k
#   = 2t(1+t)^(d-2)/(1-t)^(d+1).
# By the cross-polytope series this gives H = A_d - r(C_d-C_{d-2})/2.

Q = 22

def scaled_H(a):
    """Return 2 Q^d (d!)^2 H(s) as Gaussian integers, Q(2s+1)=a+2Qi."""
    b = 2 * Q

    def step(cur, prev, k, m):
        x, y = cur
        u, v = prev
        return k * (a*x - b*y) + m*u, k * (b*x + a*y) + m*v

    # Examples 3.5 and 3.3, respectively:
    # j^2 A_j = (2j-1)(2s+1) A_{j-1} + (j-1)^2 A_{j-2}
    # j   C_j =        (2s+1) C_{j-1} + (j-1)   C_{j-2}
    # Scale both sequences at index j by D_j = Q^j (j!)^2.
    A0 = C0 = (1, 0)
    A1 = C1 = (a, b)
    for j in range(2, d):
        A0, A1 = A1, step(A1, A0, 2*j - 1, Q**2 * (j-1)**4)
        C0, C1 = C1, step(C1, C0, j, Q**2 * j * (j-1)**3)

    A = step(A1, A0, 2*d - 1, Q**2 * (d-1)**4)
    # d(C_d-C_{d-2}) = (2s+1)C_{d-1} - C_{d-2}.
    loss = step(C1, C0, d, -Q**2 * d * (d-1)**2)
    return 2*A[0] - r*loss[0], 2*A[1] - r*loss[1]

def norm_sq(z):
    x, y = z
    return x*x + y*y

left = norm_sq(scaled_H(11))   # s = -1/4 + i
right = norm_sq(scaled_H(14))  # s = -2/11 + i
assert left > 0
ratio_floor = right // left   # The common scale cancels exactly.

print(json.dumps({
    "violates": ratio_floor == 0,
    "parameters": f"r={r}, dimension={d}",
    "value": f"floor(|H(-2/11+i)|^2 / |H(-1/4+i)|^2) = {ratio_floor}",
    "construction": (
        f"Vertices (j,b) with 0<=j<{r} and b in {{0,1}}; vertices are "
        "adjacent iff their j indices differ. Take the convex hull of both "
        "signed unit-vector differences for every edge in the vertex lattice. "
        "For part (ii), delete vertex (0,1) from the graph for the second member."
    )
}))
