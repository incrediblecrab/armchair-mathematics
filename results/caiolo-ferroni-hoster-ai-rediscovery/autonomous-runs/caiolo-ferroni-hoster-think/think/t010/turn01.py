import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, expand, symbols


def gamma(q, k):
    @lru_cache(None)
    def gaussian(n, j):
        if j == 0 or j == n:
            return 1
        return gaussian(n - 1, j - 1) + q**j * gaussian(n - 1, j)

    # A nonempty flat is the intersection with its affine span.
    # A horizontal d-space must lie in a chosen slice; a transverse
    # d-space meets every slice and is spanned by any two of its sections.
    s = q*q + q + 1
    flats = (1, k*q**3, q**6 + k*q**2*s,
             (q**4 + k*q)*s, q**2*s + k)

    beta = []
    for mask in range(16):
        ranks = [i for i in range(1, 5) if mask & (1 << (i - 1))]
        count = flats[ranks[0]] if ranks else 1
        for i, j in zip(ranks, ranks[1:]):
            # Every ambient superspace of a nonempty flat is spanned
            # by its section, so the upper interval is a subspace lattice.
            count *= gaussian(5 - i, j - i)
        beta.append(count)

    # Subset Mobius inversion takes flag counts to the flag h-vector.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]

    # Theorem 4.9: complements of stable subsets of {1,2,3}.
    return tuple(map(expand, (beta[15], beta[14] + beta[13] + beta[11],
                              beta[10])))


q, u = symbols("q u")
# All flag counts are affine in k. The value at k=1 is only a
# polynomial extrapolation; the matroid construction uses 2 <= k <= q.
a0, b0, c0 = gamma(q, 1)
a, b_at_two, c_at_two = gamma(q, 2)
b, c = expand(b_at_two - b0), expand(c_at_two - c0)

# With y=k-1, (A,B,C)=(a*y, b0+b*y, c0+c*y).
# Certify b0>a>0 and b>C>0 throughout 1 <= y <= q-1.
# Then B^2 >= 4*b0*b*y > 4*A*C.
def positive_for_q_ge_two(expr):
    coeffs = Poly(expr.subs(q, u + 2), u).all_coeffs()
    return coeffs[-1] > 0 and all(v >= 0 for v in coeffs)


if a0 != 0 or not all(positive_for_q_ge_two(p) for p in
                      (a, c0, c, b0 - a, b - c0 - (q - 1)*c)):
    raise ArithmeticError("Family-wide discriminant certificate failed")

Q = 65537
a, b0, b, c0, c = (int(p.subs(q, Q)) for p in (a, b0, b, c0, c))


def ratio(y):
    return Fraction((b0 + b*y)**2, 4*a*y*(c0 + c*y))


# The derivative of the ratio has the sign of slope*y - b0*c0.
slope = b*c0 - 2*b0*c
if slope <= 0:
    y = Q - 1
else:
    floor_min = b0*c0 // slope
    candidates = [max(1, min(Q - 1, j)) for j in (floor_min, floor_min + 1)]
    y = min(candidates, key=ratio)

k = y + 1
A, B, C = a*y, b0 + b*y, c0 + c*y
D = B*B - 4*A*C
print(json.dumps({
    "violates": D < 0,
    "parameters": f"q={Q}, k={k}, rank=5",
    "value": f"gamma=({A},{B},{C}); B^2-4AC={D}; B^2/(4AC)={ratio(y)}",
    "construction": (
        f"Column matroid over F_{Q} (arithmetic modulo {Q}): take one "
        f"column (1,s,u,v,w) for each 0 <= s < {k} and each "
        f"(u,v,w) in F_{Q}^3. Independence is linear independence."
    )
}))
