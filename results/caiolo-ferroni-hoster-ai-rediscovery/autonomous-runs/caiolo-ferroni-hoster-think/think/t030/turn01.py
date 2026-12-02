import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, symbols

u = symbols("q")
Q = Poly(u, u, domain="ZZ")
ONE = Q**0
ZERO = ONE - ONE


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return ONE
    return gaussian(n - 1, k - 1) + Q**k * gaussian(n - 1, k)


def exact_div(poly, integer):
    return poly.exquo(ONE * integer, auto=False)


def gammas(points):
    # Keep every coordinate hyperplane. A line not contained in one meets
    # them in at least two distinct points: they have no common point.
    # Thus every ambient flat of rank >= 2 is still spanned.
    #
    # Z[i][j] counts rank-j flats above any given rank-i flat. Summing
    # incidence entries by terminal rank turns convolution into matrix
    # multiplication, since these row sums depend only on the initial rank.
    Z = [[ZERO] * 6 for _ in range(6)]
    for i in range(6):
        for j in range(i, 6):
            Z[i][j] = gaussian(5 - i, j - i)
    Z[0][1] = points

    def dual_chow_at(x):
        # chi = zeta^{-1} zeta^rev, so Z^rev * rev_chi = Z.
        rev_chi = [[ZERO] * 6 for _ in range(6)]
        for i in range(6):
            rev_chi[i][i] = ONE
        h = [ZERO] * 5 + [ONE]
        for i in range(4, -1, -1):
            for j in range(i + 1, 6):
                rev_chi[i][j] = Z[i][j] - sum(
                    x**(k - i) * Z[i][k] * rev_chi[k][j]
                    for k in range(i + 1, j + 1)
                )
                kernel = (-1)**(j - i) * rev_chi[i][j]
                # Back substitution for H* = -(bar kernel)^{-1}.
                h[i] += exact_div(kernel, x - 1) * h[j]
        return h[0]

    A = dual_chow_at(0)
    C = dual_chow_at(-1)
    B = exact_div(dual_chow_at(2) - 81 * A - 4 * C, 18)
    return A, B, C


N = gaussian(5, 1)
A0, B0, C = gammas(N)
A1, B1, C1 = gammas(N - ONE)

# Dependence on the retained count is affine: only Z[0][1] changes,
# and a strict rank chain leaves rank zero only once.
# With d deletions and z = q^4 - d, this gives A = a*z, B = b*z + k.
a, b = A0 - A1, B0 - B1
k = B0 - b * Q**4
assert A0 == a * Q**4 and C == C1


def positive_for_positive_q(poly):
    coeffs = poly.all_coeffs()
    return all(v >= 0 for v in coeffs) and any(v > 0 for v in coeffs)


# B^2 - 8*A*C = (b*z-k)^2 + 4*z*(b*k-2*a*C).
assert all(positive_for_positive_q(f) for f in (a, b, k, C, b*k - 2*a*C))

q = 65537
a, b, k, C, N = (int(f.eval(q)) for f in (a, b, k, C, N))
hi = q**4
lo = hi - (q - 1)**4  # only points with all coordinates nonzero are deletable

# (b*z+k)^2/z decreases up to k/b and increases thereafter.
clamp = lambda z: max(lo, min(hi, z))
z = min((clamp(k // b), clamp(k // b + 1)),
        key=lambda v: Fraction((b*v + k)**2, v))
d = hi - z
A, B = a*z, b*z + k
delta = B*B - 4*A*C

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={q}, deleted={d}, retained={N-d}",
    "value": (f"gamma=({A},{B},{C}); B^2-4AC={delta}; "
              f"B^2/(4AC)={Fraction(B*B, 4*A*C)}"),
    "construction": (
        f"Start with the one-dimensional subspaces of F_{q}^5, with "
        f"independence given by linear independence of representatives. "
        f"Delete the first {d} points represented by (1,a,b,c,d') with "
        f"a,b,c,d' in 1..{q-1}, in lexicographic order on those integer "
        f"tuples. Retain every other point. Arithmetic is modulo {q}."
    )
}))
