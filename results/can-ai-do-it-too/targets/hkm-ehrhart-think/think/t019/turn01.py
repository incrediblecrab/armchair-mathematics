import json


# Why the lattice-point deficits add:
# For a zero-sum integer vector let T be its total positive mass, and
# S_j the sum of absolute coordinates in pair j. Membership in hP is
# equivalent to T <= h and every S_j <= h. Indeed, transporting mass
# along an edge costs one. Direct matching is possible unless S_j > T:
# sources in two different parts jointly see every sink, so the only
# possible matching deficit is within one part. Its excess S_j - T
# can all be routed in two steps through a vertex outside that part.
# Thus the minimum cost is max(T, max_j S_j).
#
# In the complete-graph ball T <= h, at most one pair can violate S_j <= h,
# since sum S_j = 2T. Fix the coordinates outside that pair, of l1 norm r.
# In a violating pair the signs oppose; for either orientation and given T
# the coordinates are forced. Their absolute sum is 2T-r, so the number
# of choices of T is ceil((h-r)/2) for r<h, and zero otherwise.
# The resulting one-pair deficit has generating function in h
#   ((1+t)/(1-t))^(d-1) * 2t/((1-t)^2*(1+t)).
# By Example 3.3 this is exactly the series of (C_d-C_{d-2})/2.


def step(prev, older, a, b, u):
    """Gaussian integer a*(u+20i)*prev + b*older."""
    x, y = prev
    return (a * (u*x - 20*y) + b * older[0],
            a * (20*x + u*y) + b * older[1])


def scaled_norm_squared(m, u):
    # 2s+1 = (u+20i)/10. Use the same scale (j!)^2 * 10^j
    # at both evaluation points, so no rational reductions are needed.
    d = 2*m - 1
    a0 = b0 = (1, 0)
    a1 = b1 = (u, 20)

    # A_j: Example 3.5 gives
    # j^2 A_j = (2j-1)(2s+1) A_{j-1} + (j-1)^2 A_{j-2}.
    # For B_j=C_j-C_{j-2}, the generating function in dimension j is
    # (1+z)^(s+1)*(1-z)^(-s), taking C_j=0 for j<0. Hence
    # j B_j = (2s+1) B_{j-1} + (j-3) B_{j-2}.
    for j in range(2, d + 1):
        p = 100 * (j-1)**2
        a0, a1 = a1, step(a1, a0, 2*j-1, p*(j-1)**2, u)
        b0, b1 = b1, step(b1, b0, j, p*j*(j-3), u)

    x = 2*a1[0] - m*b1[0]
    y = 2*a1[1] - m*b1[1]
    return x*x + y*y  # |2 (d!)^2 10^d H(s)|^2


m = 1800
inner = scaled_norm_squared(m, 5)  # s = -1/4 + i
outer = scaled_norm_squared(m, 6)  # s = -1/5 + i
assert inner > 0
certificate = (2 * outer) // inner
print(json.dumps({
    "violates": outer < inner,
    "parameters": f"m={m}, d={2*m-1}",
    "value": f"floor(2*|H(-1/5+i)|^2 / |H(-1/4+i)|^2) = {certificate}",
    "construction": (
        "Vertices (j,b) for 0<=j<1800 and b in {0,1}; join exactly "
        "vertices with different j. Take the convex hull of e_v-e_w "
        "over ordered adjacent pairs, in the standard integer lattice. "
        "For part (ii) compare with the graph obtained by deleting (0,1)."
    )
}))
