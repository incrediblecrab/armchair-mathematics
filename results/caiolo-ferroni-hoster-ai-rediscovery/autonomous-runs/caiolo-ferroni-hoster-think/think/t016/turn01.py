import json
from functools import lru_cache

from sympy import Poly, symbols

x = symbols("q")
Q = Poly(x, x, domain="ZZ")
ONE = Q**0
ZERO = 0 * ONE


@lru_cache(None)
def gaussian(n, k):
    if not 0 <= k <= n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gaussian(n - 1, k - 1) + Q**k * gaussian(n - 1, k)


def gamma(m):
    # Rank d+1 flats are spanned affine d-spaces. Horizontal ones must
    # lie in a chosen slice; every transverse one is spanned since m >= 2.
    flats = []
    for d in range(4):
        horizontal = gaussian(3, d)
        transverse = gaussian(4, d) - horizontal
        flats.append(m * Q**(3 - d) * horizontal + Q**(4 - d) * transverse)

    h = []
    for mask in range(16):
        dims = [d for d in range(4) if mask & (1 << d)]
        count = flats[dims[0]] if dims else ONE
        for d, e in zip(dims, dims[1:]):
            # All affine superspaces through this flat are spanned.
            count *= gaussian(4 - d, e - d)
        h.append(count)

    # Boolean Mobius inversion: flag f-vector -> flag h-vector.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]

    # Theorem 4.9: omit {}, one of {1},{2},{3}, or {1,3}.
    return h[15], h[14] + h[13] + h[11], h[10]


def positive_from(p):
    shifted = p.shift(2)
    if shifted.TC() > 0 and all(v >= 0 for v in shifted.all_coeffs()):
        return 2
    # Beyond the Cauchy root bound the sign is the leading sign.
    lead, *rest = map(int, p.all_coeffs())
    assert lead > 0
    return 2 + max((abs(v) // lead for v in rest), default=0)


# Each flag count is affine in m: only its smallest flat depends on m.
base = gamma(2)
slope = tuple(v - u for u, v in zip(base, gamma(3)))
A, B, C = base
a, b, c = slope

# D = d0 + d1*z + d2*z^2, where z = m-2.
d0 = B**2 - 4*A*C
d1 = 2*B*b - 4*(A*c + a*C)
d2 = b**2 - 4*a*c
cutoff = max(positive_from(d2), positive_from(4*d2*d0 - d1**2))
# Above the cutoff D has positive leading coefficient and no real zero in z.

q = 2**61 - 1  # Mersenne prime
m = (q + 1) // 2
assert q >= cutoff
A, B, C = (int((u + (m - 2)*v).eval(q)) for u, v in zip(base, slope))
D = B*B - 4*A*C
assert min(A, B, C) > 0 and D > 0

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={q}, m={m}",
    "value": f"gamma=({A},{B},{C}); D={D}; all-density cutoff q>={cutoff}",
    "construction": (
        f"Column matroid over F_{q} of all vectors (1,t,u,v,w) with "
        f"0 <= t < {m} and u,v,w arbitrary residues modulo {q}."
    ),
}))
