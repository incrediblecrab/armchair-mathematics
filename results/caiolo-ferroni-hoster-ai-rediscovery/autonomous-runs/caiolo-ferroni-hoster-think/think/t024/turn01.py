import json
from fractions import Fraction
from functools import lru_cache
from sympy import Poly, Symbol, expand

q = Symbol("q")

@lru_cache(None)
def gaussian(d, k):
    if k == 0 or k == d:
        return 1
    return expand(gaussian(d - 1, k) + q**(d - k) * gaussian(d - 1, k - 1))

def gamma(n):
    # Every ambient line is spanned by retained points, hence so is every
    # higher flat. Only the choice of a first flat of rank 1 is restricted.
    h = []
    for mask in range(16):
        i, count = 0, 1
        for j in range(1, 5):
            if mask & (1 << (j - 1)):
                count *= n if (i, j) == (0, 1) else gaussian(5 - i, j - i)
                i = j
        h.append(count)

    # Flag f -> flag h by subset inversion; then Theorem 4.9.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return tuple(map(expand, (h[15], h[14] + h[13] + h[11], h[10])))

# A and B are affine in n, and C is constant. The evaluations at 0 and 1
# extract their formal coefficients; they do not represent matroids.
a0, b0, c = gamma(0)
a1, b1, c1 = gamma(1)
u, v = expand(a1 - a0), expand(b1 - b0)
w = expand(u*b0 - v*a0)
assert c1 == c and u == q**6

# u*B = v*A + w, so
# u^2*(B^2 - 8*A*C) = (v*A - w)^2 + 4*A*(v*w - 2*C*u^2).
# A is nonnegative by Theorem 4.9 for geometric lattices.
margin = Poly(v*w - 2*c*u**2, q)
assert all(k >= 0 for k in margin.all_coeffs())

Q = 65537
U, V, A0, B0, C = (int(f.subs(q, Q)) for f in (u, v, a0, b0, c))
N = sum(Q**i for i in range(5))
lo = N - (Q - 1)**4  # Union of the five coordinate hyperplanes.

# Every line meets that union in at least two points: otherwise its sole
# intersection point would belong to all five coordinate hyperplanes.
# Adding a lexicographic prefix of the complement realizes every n in [lo,N].
def ratio(n):
    return Fraction((V*n + B0)**2, 4*(U*n + A0)*C)

# The derivative has the sign of U*V*n + 2*V*A0 - U*B0.
assert min(U, V, C, U*lo + A0, V*lo + B0) > 0
floor_opt = (U*B0 - 2*V*A0) // (U*V)
n = min((max(lo, min(N, k)) for k in (floor_opt, floor_opt + 1)), key=ratio)
A, B = U*n + A0, V*n + B0
D = B*B - 4*A*C

print(json.dumps({
    "violates": D < 0,
    "parameters": f"q={Q}, retained_points={n}",
    "value": f"gamma=({A},{B},{C}); B^2-4AC={D}; B^2/(4AC)={ratio(n)}",
    "construction": (
        f"Vector matroid over F_{Q}. Take one column per projective point "
        "of F_q^5 having a zero coordinate, normalized with first nonzero "
        f"coordinate 1. Add the first {n-lo} columns (1,a,b,c,d) in "
        f"lexicographic order on integers 1 <= a,b,c,d <= {Q-1}."
    )
}))
