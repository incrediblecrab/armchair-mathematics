import json
from fractions import Fraction
from functools import lru_cache

import sympy as sp

q, u = sp.symbols("q u")


@lru_cache(None)
def gaussian(d, k):
    if k == 0 or k == d:
        return sp.Integer(1)
    return sp.expand(gaussian(d - 1, k - 1) + q**k * gaussian(d - 1, k))


# Retain the five coordinate hyperplanes, then add points in lexicographic
# order. Every line meets their union in at least two points: otherwise its
# unique intersection point would belong to all five hyperplanes.
# Thus every ambient flat of rank >= 2 is still spanned.
h = gaussian(4, 1)
n = h + u  # The full space has h + q**4 points.


@lru_cache(None)
def flag_count(mask):
    count = sp.Integer(1)
    prev = 0
    for j in range(1, 5):
        if mask & (1 << (j - 1)):
            count *= n if j == 1 else gaussian(5 - prev, j - prev)
            prev = j
    return count


def beta(mask):
    total = 0
    sub = mask
    while True:
        sign = (-1) ** bin(mask ^ sub).count("1")
        total += sign * flag_count(sub)
        if sub == 0:
            return sp.expand(total)
        sub = (sub - 1) & mask


# Theorem 4.9: the allowed omitted ranks are {}, {1}, {2}, {3}, {1,3}.
a = beta(0b1111)
b = sp.expand(sum(beta(0b1111 ^ (1 << i)) for i in range(3)))
c = beta(0b1010)

L, B, D = a.coeff(u), b.coeff(u), b.subs(u, 0)
assert L == q**6 and a == L * u
assert b == sp.expand(B * u + D) and not c.has(u)

# b^2 - 8ac = (Bu-D)^2 + 4u(BD-2Lc). Certify the strict bound for
# every q >= 2, not just for the field used below.
margin = sp.Poly(B * D - 2 * L * c, q)
assert margin.LC() > 0 and all(v >= 0 for v in margin.all_coeffs())

Q = 65537
L, B, D, C = (int(f.subs(q, Q)) for f in (L, B, D, c))
lo, hi = Q**4 - (Q - 1)**4, Q**4
assert min(lo, L, B, D, C) > 0

# (Bu+D)^2/u decreases up to D/B and increases thereafter.
k = D // B
candidates = {min(hi, max(lo, j)) for j in (k, k + 1)}
v = min(candidates, key=lambda j: Fraction((B * j + D)**2, 4 * L * j * C))
A, G = L * v, B * v + D
delta = G**2 - 4 * A * C
points = int(h.subs(q, Q)) + v

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"q={Q}, rank=5, retained_points={points}",
    "value": f"gamma=[{A},{G},{C}]; b^2-4ac={delta}",
    "construction": (
        f"In PG(4,{Q}) retain every projective point having a zero coordinate. "
        f"Also retain the first {v - lo} points (1,i,j,k,l) with entries "
        f"i,j,k,l in 1..{Q - 1}, ordered lexicographically as integer tuples. "
        f"Independence is linear independence of representatives over F_{Q}."
    ),
}))
