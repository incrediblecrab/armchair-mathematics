import json
from functools import lru_cache

import sympy as sp

q, m = sp.symbols("q m")


@lru_cache(None)
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return sp.expand(gaussian(n - 1, k)
                     + q**(n - k) * gaussian(n - 1, k - 1))


# Z[i,j] counts rank-j superflats of any fixed rank-i flat.
# Summing interval entries this way turns convolution into matrix
# multiplication; reversal and sign twist still use the rank gap j-i.
Z = sp.eye(6)
Z[0, 5] = 1
for j in range(1, 5):
    d = j - 1
    # A transverse affine d-flat is spanned by its retained points
    # because m >= 2. A horizontal one survives in exactly m slices.
    transverse = q**(4 - d) * (gaussian(4, d) - gaussian(3, d))
    horizontal = m * q**(3 - d) * gaussian(3, d)
    Z[0, j] = sp.expand(transverse + horizontal)

for i in range(1, 5):
    for j in range(i + 1, 6):
        # Every affine superflat of a surviving flat also survives.
        Z[i, j] = gaussian(5 - i, j - i)

mu = Z.inv()


def dual_chow_at(x):
    x = sp.Integer(x)
    h = [sp.Integer(1)]
    for j in range(1, 6):
        total = 0
        for i in range(j):
            # chi^rev = mu^rev * zeta; then apply the sign twist.
            kernel = (-1)**(j - i) * sum(
                x**(k - i) * mu[i, k] * Z[k, j]
                for k in range(i, j + 1)
            )
            total += h[i] * kernel
        # The reduced kernel has diagonal -1 and off-diagonal K/(x-1).
        h.append(sp.expand(total / (x - 1)))
    return h[5]


# H*(x) = A(1+x)^4 + B*x*(1+x)^2 + C*x^2.
A = dual_chow_at(0)
C = dual_chow_at(-1)
B = sp.expand((dual_chow_at(2) - 81*A - 4*C) / 18)

# A positive constant and nonnegative coefficients after this shift
# prove -Gamma(-q) > 0 for every q >= m >= 2.
s, u = sp.symbols("s u")
certificate = sp.Poly(
    (-A + q*B - q**2*C).subs({q: s + 2, m: u + 2}), s, u
)
assert certificate.coeff_monomial((0, 0)) > 0
assert all(c >= 0 for c in certificate.coeffs())

prime = 65537
slices = (prime + 1) // 2
at = {q: prime, m: slices}
a, b, c = (int(f.subs(at)) for f in (A, B, C))
disc = b*b - 4*a*c

print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={prime}, m={slices}",
    "value": f"gamma coefficients=({a},{b},{c}); B^2-4AC={disc}",
    "construction": (
        f"Vector matroid over F_{prime}, one column (1,t,u,v,w) for "
        f"each integer 0 <= t < {slices} and each (u,v,w) in F_{prime}^3. "
        f"Independence is linear independence modulo {prime}."
    ),
}))
