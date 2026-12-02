import json
from fractions import Fraction
from functools import lru_cache

import sympy as sp

Q = sp.Symbol("Q")


@lru_cache(None)
def gaussian(d, j):
    if j == 0 or j == d:
        return 1
    return sp.expand(gaussian(d - 1, j - 1) + Q**j * gaussian(d - 1, j))


def gamma(n):
    # Every ambient line is spanned, hence so is every higher-dimensional flat.
    # After the first flat, extensions are counted in its vector-space quotient.
    flags = []
    for mask in range(16):
        count, prev = 1, 0
        for j in range(1, 5):
            if mask & (1 << (j - 1)):
                count *= n if j == 1 else gaussian(5 - prev, j - prev)
                prev = j
        flags.append(count)

    def beta(mask):
        return sum((-1)**bin(mask ^ sub).count("1") * flags[sub]
                   for sub in range(16) if (sub & mask) == sub)

    # Theorem 4.9: omit no rank, one of {1,2,3}, or the stable pair {1,3}.
    return tuple(sp.expand(z) for z in (
        beta(15), beta(14) + beta(13) + beta(11), beta(10)
    ))


# Each flag count is affine in n. T is the number of lines through a point;
# each needs a second retained point, so s = n - T >= 1.
T = gaussian(4, 1)
a0, v, c = gamma(T)                  # formal affine intercept at s = 0
a1, b1, c1 = gamma(T + 1)
u = sp.expand(b1 - v)
assert a0 == 0 and a1 == Q**6 and c1 == c

# a = Q^6 s, b = u s + v. The discriminant equals
# (u s - v)^2 + 4 s (u v - Q^6 c). Certify the sign for every prime power.
for expr in (u, v, c, u*v - Q**6*c):
    coefs = sp.Poly(expr, Q).all_coeffs()
    assert all(k >= 0 for k in coefs) and any(k > 0 for k in coefs)

q = 65537
T, u, v, c = (int(f.subs(Q, q)) for f in (T, u, v, c))
N = 1 + q + q**2 + q**3 + q**4

# Start with the union of the five coordinate hyperplanes. On a vector
# 2-space, the coordinate forms span its dual, so two have distinct kernel
# points. Thus every projective line already contains two retained points.
base = N - (q - 1)**4
lo, hi = base - T, N - T
assert 1 <= lo <= hi


def ratio(s):
    return Fraction((u*s + v)**2, 4*q**6*s*c)


# The ratio decreases up to s = v/u and increases thereafter.
s0 = v // u
s = min((max(lo, min(hi, j)) for j in (s0, s0 + 1)),
        key=lambda j: (ratio(j), j))
n = T + s
a, b = q**6*s, u*s + v
D = b*b - 4*a*c

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={q}, retained_points={n}",
    "value": f"gamma=[{a},{b},{c}]; b^2-4ac={D}; b^2/(4ac)={ratio(s)}",
    "construction": (
        f"Use the vector matroid over F_{q} of the following columns in F_{q}^5. "
        "Represent each projective point by its vector with first nonzero entry 1. "
        f"Take all vectors so normalized having a zero coordinate, then the first "
        f"{n - base} remaining normalized vectors in lexicographic order, "
        f"using residues 0 through {q - 1}."
    )
}))
