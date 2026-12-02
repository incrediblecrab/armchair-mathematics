import json
from fractions import Fraction
from math import prod


def gaussian(n, r, q):
    return (prod(q**(n-i) - 1 for i in range(r))
            // prod(q**(i+1) - 1 for i in range(r)))


def gamma(q, points):
    # Every projective line retains at least two points. Hence every
    # subspace of rank >= 2 is spanned, and all such flats are unchanged.
    # Count flags by choosing each successive subspace in the quotient.
    beta = []
    for mask in range(16):
        flags, prev = 1, 0
        for r in range(1, 5):
            if mask & (1 << (r-1)):
                flags *= points if r == 1 else gaussian(5-prev, r-prev, q)
                prev = r
        beta.append(flags - sum(beta[s] for s in range(mask)
                                if (s & mask) == s))

    # Theorem 4.9: complements of {}, {1}, {2}, {3}, and {1,3}.
    return beta[15], beta[14] + beta[13] + beta[11], beta[10]


q = 65537  # prime
J = q**3 + q**2 + q + 1  # points at infinity
step = (q-1)**3

# Keep infinity and the affine points satisfying
# x1 < k or x2*x3*x4 == 0 (residues represented by 0,...,q-1).
# Every affine line has a varying coordinate, so meets its zero
# hyperplane as well as infinity. This works for every 1 <= k <= q.
def affine_points(k):
    return q**4 - (q-k)*step


# Expanding the flag inversion above for J+m points gives
# A=q^6*m, B=h+b*m, C=(q*J)^2. In particular B^2 >= 4*h*b*m
# > 8*A*C, since h > q^6*J and b >= 2*q^2*J for every q >= 2.
b = 2*q**2*J + q**4 - q**2
h = q**6*J + q**8 + 2*q**7 + 3*q**6 + 2*q**5 + 2*q**4

# m/(h+b*m)^2 increases up to m=h/b and decreases thereafter.
# Only the two bracketing integers k, clipped to [1,q], can maximize it.
k_floor = (h - b*affine_points(0)) // (b*step)
candidates = {max(1, min(q, k_floor+i)) for i in (0, 1)}


def certificate(k):
    m = affine_points(k)
    A, B, C = gamma(q, J+m)
    assert (A, B, C) == (q**6*m, h+b*m, (q*J)**2)
    return Fraction(4*A*C, B*B), k, A, B, C


ratio, k, A, B, C = max(certificate(k) for k in candidates)
delta = B*B - 4*A*C
print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={q}, k={k}",
    "value": f"gamma=[{A},{B},{C}]; B^2-4AC={delta}; 4AC/B^2={ratio}",
    "construction": (
        f"Vector matroid over F_{q}, one representative per projective "
        "point [z:x1:x2:x3:x4]. Keep every point with z=0. For z!=0 "
        f"normalize z=1 and keep the point iff x1 is in 0,...,{k-1} "
        "or at least one of x2,x3,x4 is zero."
    )
}))
