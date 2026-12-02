import json
from functools import lru_cache

from sympy import Poly, QQ, Rational, oo, symbols

v = symbols("q")
q = Poly(v, v, domain=QQ)
one = q**0
zero = one - one


@lru_cache(None)
def gaussian(n, k):
    if not 0 <= k <= n:
        return zero
    if k == 0 or k == n:
        return one
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


# Z[i][j] counts rank-j flats above one rank-i flat. Every transverse
# affine subspace is spanned: two retained parallel sections suffice.
# A level subspace survives exactly when its level is retained.
Z = [[zero] * 6 for _ in range(6)]
Z[0][0] = one
for j in range(1, 6):
    d = j - 1
    # Of all affine d-flats, delete half of those directed along v_1=0.
    Z[0][j] = q**(4 - d) * (
        gaussian(4, d) - gaussian(3, d).mul_ground(Rational(1, 2))
    )
for i in range(1, 6):
    for j in range(i, 6):
        # Every affine superspace of a surviving flat survives.
        Z[i][j] = gaussian(5 - i, j - i)

# Rank aggregation turns convolution into matrix multiplication here:
# above every nonempty flat, the upper interval is a subspace lattice.
mu = [[zero] * 6 for _ in range(6)]
for i in range(6):
    mu[i][i] = one
    for j in range(i + 1, 6):
        mu[i][j] = -sum((mu[i][k] * Z[k][j] for k in range(i, j)), zero)


def dual_chow_at(x):
    h = [zero] * 6
    h[5] = one
    for i in range(4, -1, -1):
        for j in range(i + 1, 6):
            # chi^rev = mu^rev * zeta; sign-twist, then divide by x-1.
            rev = sum(
                (x**(k - i) * mu[i][k] * Z[k][j] for k in range(i, j + 1)),
                zero,
            )
            reduced = rev.mul_ground(Rational((-1)**(j - i), x - 1))
            # The reduced kernel has diagonal -1, and H* is its negative inverse.
            h[i] += reduced * h[j]
    return h[0]


# H*(x) = A(1+x)^4 + Bx(1+x)^2 + Cx^2.
A = dual_chow_at(0)
C = dual_chow_at(-1)
B = (dual_chow_at(2) - 81 * A - 4 * C).mul_ground(Rational(1, 18))
delta = B * B - 4 * A * C

# Exact Sturm certificate, stronger than checking just the chosen field.
assert delta.eval(4) > 0 and delta.count_roots(4, oo) == 0

size = 2**20
value = delta.eval(size)
assert value.is_Integer
print(json.dumps({
    "violates": int(value) < 0,
    "parameters": "rank=5, q=2^20, retained fraction=1/2",
    "value": f"B^2-4AC={value}",
    "construction": (
        "Over GF(2^20), take the column matroid with one column "
        "(1,a,b,c,d)^T for each a,b,c,d in GF(2^20) satisfying "
        "Tr_{GF(2^20)/GF(2)}(a)=0. Independence is linear independence "
        "over GF(2^20)."
    ),
}))
