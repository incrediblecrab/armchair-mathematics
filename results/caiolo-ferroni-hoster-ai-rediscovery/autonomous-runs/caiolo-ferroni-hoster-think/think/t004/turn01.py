import json
from functools import lru_cache

from sympy import Poly, symbols

z = symbols("q")
q = Poly(z, z, domain="ZZ")
one = q**0


@lru_cache(None)
def gaussian(n, k):
    """Number of k-dimensional subspaces of an n-dimensional space."""
    if k == 0 or k == n:
        return one
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


def dual_chow_at(x):
    # On a rank-j interval, chi_rev = product(1 - q**i*x, i=0,...,j-1).
    # Sign twist and division by x-1 leave product(q**i*x-1, i=1,...,j-1).
    reduced = [None, one]
    for j in range(2, 6):
        reduced.append(reduced[-1] * (q**(j - 1) * x - 1))

    # Group the off-diagonal terms of bar_kernel * H = -identity by rank.
    h = [one]
    for d in range(1, 6):
        h.append(sum(gaussian(d, j) * reduced[j] * h[d - j]
                     for j in range(1, d + 1)))
    return h[5]


A = dual_chow_at(0)
C = dual_chow_at(-1)
# H*(-2) = A - 2B + 4C.
B = (A + 4*C - dual_chow_at(-2)).exquo(2*one)
D = B**2 - 4*A*C

# A nonzero polynomial with positive nonzero coefficients is positive at q>0.
assert not D.is_zero and all(c > 0 for c in D.coeffs())
assert [(p.degree(), p.LC()) for p in (A, B, C, D)] == [
    (10, 1), (9, 3), (8, 1), (18, 5)
]

order = 2**31 - 1
a, b, c, d = (int(p.eval(order)) for p in (A, B, C, D))
print(json.dumps({
    "violates": d < 0,
    "parameters": f"rank=5, q={order}",
    "value": f"A={a}; B={b}; C={c}; B^2-4AC={d}",
    "construction": (
        f"Over the integers modulo the prime {order}, take as columns all "
        "nonzero length-5 vectors whose first nonzero coordinate is 1. "
        "A set of columns is independent exactly when it is linearly independent."
    )
}))
