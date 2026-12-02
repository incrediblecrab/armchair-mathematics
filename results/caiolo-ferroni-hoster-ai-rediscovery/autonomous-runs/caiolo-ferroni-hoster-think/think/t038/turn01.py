import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, symbols

z = symbols("q")
Q = Poly(z, z, domain="ZZ")
one = Q**0
zero = one - one


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return one
    return gaussian(n - 1, k - 1) + Q**k * gaussian(n - 1, k)


def gamma(flag_counts):
    # Boolean-lattice inversion: flag f-vector -> flag h-vector.
    h = flag_counts.copy()
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    # Theorem 4.9: omit {}, {1}, {2}, {3}, or {1,3} from [4].
    return h[15], h[14] + h[13] + h[11], h[10]


N = gaussian(5, 1)
full, lost_per_point = [], []
for mask in range(16):
    count, prev = one, 0
    for r in range(1, 5):
        if mask & (1 << (r - 1)):
            count *= gaussian(5 - prev, r - prev)
            prev = r
    full.append(count)
    # A flag specifying a point contains exactly one; all points are equivalent.
    lost_per_point.append(count.exquo(N) if mask & 1 else zero)

Af, Bf, C = gamma(full)
a, b, c = gamma(lost_per_point)
assert c.is_zero

# With d deletions, A=Af-d*a and B=Bf-d*b, hence a*B=b*A+v.
# (b*A-v)^2 >= 0 gives a^2*B^2 >= 4*b*A*v.
v = a * Bf - b * Af


def positive_for_positive_q(poly):
    return not poly.is_zero and all(k >= 0 for k in poly.all_coeffs())


assert all(positive_for_positive_q(poly)
           for poly in (a, b, C, v, b * v - 2 * a**2 * C))
# Consequently B^2 > 8*A*C for every admissible restriction with A>0.

q = 65537
N, Af, Bf, C, a, b, v = (
    int(poly.eval(q)) for poly in (N, Af, Bf, C, a, b, v)
)

# Keep the five coordinate hyperplanes. A line not contained in any of
# them meets each, and those intersections cannot all be the same point.
# The other (q-1)^4 points can therefore be deleted in any order.
# A/(b*A+v)^2 is maximized at A=v/b; only its two neighbors matter.
d_floor = (b * Af - v) // (a * b)
assert 0 <= d_floor < (q - 1)**4


def collision_ratio(d):
    return Fraction(4 * (Af - d * a) * C, (Bf - d * b)**2)


d = max((d_floor, d_floor + 1), key=collision_ratio)
A, B = Af - d * a, Bf - d * b
assert min(A, B, C) > 0
D = B * B - 4 * A * C

print(json.dumps({
    "violates": D < 0,
    "parameters": f"rank=5, q={q}, retained={N-d}, deleted={d}",
    "value": f"B^2-4AC={D}; (A,B,C)=({A},{B},{C})",
    "construction": (
        f"Column matroid over GF({q}). Take all nonzero vectors of length 5 "
        "whose first nonzero coordinate is 1. Among the vectors with all "
        f"coordinates nonzero, delete the lexicographically last {d}, "
        f"ordering field elements by residues 0 through {q-1}."
    )
}))
