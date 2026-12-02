import json
from functools import lru_cache

import sympy as sp

q, s = sp.symbols("q s")


@lru_cache(None)
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


def flag_count(mask):
    # Bit d selects affine dimension d, hence matroid rank d+1.
    dims = [d for d in range(4) if mask & (1 << d)]
    if not dims:
        return 1
    d = dims[0]

    # Every transverse d-flat spans itself on the slab: it meets at
    # least two full layers. The only missing flats are horizontal
    # flats in the q-s omitted layers (this also counts missing points).
    count = (q**(4 - d) * gaussian(4, d)
             - (q - s) * q**(3 - d) * gaussian(3, d))
    for e in dims[1:]:
        # Every ambient e-flat containing a surviving flat survives.
        count *= gaussian(4 - d, e - d)
        d = e
    return count


flags = [flag_count(mask) for mask in range(16)]


def beta(mask):
    return sum((-1)**((mask ^ sub).bit_count()) * flags[sub]
               for sub in range(16) if (sub & mask) == sub)


# Theorem 4.9: omit a stable subset of ranks {1,2,3}, never rank 4.
A = beta(0b1111)
B = sum(beta(0b1111 ^ (1 << i)) for i in range(3))
C = beta(0b1010)  # omit ranks 1 and 3

# -Gamma(-q) is affine in s, so it suffices to prove positivity at
# both endpoints. Shifting q by 2 gives exact coefficient certificates
# on the entire range q >= 2, without sampling field sizes.
gap = q * B - A - q**2 * C
for width in (2, q):
    cert = sp.Poly(gap.subs(s, width), q).shift(2)
    assert cert.eval(0) > 0 and min(cert.all_coeffs()) >= 0

m = 20
Q = 2**m
S = Q // 2
values = [v.subs({q: Q, s: S}) for v in (A, B, C)]
assert all(v.is_Integer and v > 0 for v in values)
a, b, c = map(int, values)
discriminant = b*b - 4*a*c

print(json.dumps({
    "violates": discriminant < 0,
    "parameters": f"rank=5, q=2^{m}={Q}, s={S}",
    "value": f"gamma=({a},{b},{c}); B^2-4AC={discriminant}",
    "construction": (
        f"Over K=GF(2^{m}), take the column matroid of all vectors "
        "(1,u,v,w,z) with u,v,w,z in K and absolute trace "
        "Tr_{K/GF(2)}(u)=0. Independence is linear independence over K."
    )
}))
