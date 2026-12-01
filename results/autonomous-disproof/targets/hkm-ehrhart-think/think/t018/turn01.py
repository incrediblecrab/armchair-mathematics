import json
from math import factorial

# Write M for the total positive mass of an integer vector of sum zero.
# The complete-graph dilation kP is described by M <= k: match positive
# units to negative units, using one oriented edge per match.
#
# For multipartite graphs the extra constraints are p_B + q_B <= k,
# where p_B, q_B are the positive and negative masses in each part B.
# Necessity holds on each edge vector. For sufficiency, direct matches
# exist if p_B + q_B <= M for all B, by Hall's theorem: sources from
# two different parts collectively see all sinks. Otherwise exactly one
# part is overloaded. Match its excess L = p_B + q_B - M internally,
# routing those L units via an outside vertex. The residual masses obey
# Hall at total M-L, so the cost is M+L <= k.
#
# In the complete-graph dilation at most one part can violate its bound,
# since the total absolute mass is 2M <= 2k. For a violating pair, fix
# all other coordinates, of absolute mass r. The pair has opposite signs
# and absolute mass 2M-r, so there are two orientations for each integer
# (k+r)/2 < M <= k. Thus the series of excluded counts for ONE pair is
#   ((1+t)/(1-t))^(d-1) * 2t/((1-t)(1-t^2))
# = 2t(1+t)^(d-2)/(1-t)^(d+1).
# By Example 3.3 this gives (C_d-C_{d-2})/2. The exclusions add exactly.
#
# The growth estimates used to select the probes follow at u=1 from
# the dimension generating functions (also obtained from Examples 3.3, 3.5):
#   sum C_j(s) u^j = (1+u)^s / (1-u)^(1+s),
#   sum A_j(s) u^j = (1-u)^(-1-2s) * sum_k binom(s,k)^2 u^(2k).
# The certificate below uses only integer arithmetic, not these estimates.

def step(w, a, x, b, y):
    """Gaussian integer a*w*x + b*y."""
    u, v = w
    h, k = x
    return (a * (u*h - v*k) + b*y[0],
            a * (u*k + v*h) + b*y[1])


def norm_numerator(d, m, w, fac):
    # w = 8(2s+1). Scale A_j by 8^j (j!)^2 and B_j=C_j-C_{j-2}
    # by 8^j j!, taking C_j=0 for j<0. Example 3.5 gives the A step.
    # Multiplying the C generating function by 1-u^2 and differentiating
    # gives j B_j = (2s+1) B_{j-1} + (j-3) B_{j-2}.
    a0 = b0 = (1, 0)
    a1 = b1 = w
    for j in range(2, d + 1):
        a0, a1 = a1, step(w, 2*j-1, a1, 64*(j-1)**4, a0)
        b0, b1 = b1, step(w, 1, b1, 64*(j-1)*(j-3), b0)

    # Common denominator of H at both probes: 2 * 8^d * (d!)^2.
    re = 2*a1[0] - m*fac*b1[0]
    im = 2*a1[1] - m*fac*b1[1]
    return re*re + im*im


d, m = 1024, 512
fac = factorial(d)
den2 = (2 * 8**d * fac**2)**2
left = norm_numerator(d, m, (3, 5), fac)   # s = (-5+5i)/16
right = norm_numerator(d, m, (4, 5), fac)  # s = (-4+5i)/16

# The exact integer floors give short, independently comparable bounds
# on the two squared moduli; the separator 1/256 has scaled square 256.
scale = 1 << 24
print(json.dumps({
    "violates": right < left,
    "parameters": "d=1024, m=512; type (2 repeated 512 times, 1)",
    "value": (f"floor(2^24 |H((p+5i)/16)|^2): "
              f"p=-5: {scale*left//den2}; p=-4: {scale*right//den2}"),
    "construction": ("Vertices 0 through 1024. Join every distinct pair except "
                     "{2j,2j+1} for 0 <= j < 512. For (ii), delete vertex 0.")
}))
