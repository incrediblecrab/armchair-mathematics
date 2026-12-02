import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from sympy import Poly, expand, symbols

q, y = symbols("q y")


@lru_cache(None)
def gaussian(r, k):
    if k == 0 or k == r:
        return 1
    return expand(gaussian(r - 1, k - 1) + q**k * gaussian(r - 1, k))


def space_flags(r, ranks):
    count = 1
    for k in reversed(ranks):
        count *= gaussian(r, k)
        r = k
    return count


N = gaussian(5, 1)
h = N - q**4
n = h + y  # Number of retained points; this shift simplifies the discriminant.


def flags(ranks):
    # Retain all five coordinate hyperplanes. A line not contained in one
    # meets them in at least two distinct points: they have no common point.
    # Thus every subspace of rank >= 2 is still spanned and gives one flat.
    if 1 not in ranks:
        return space_flags(5, ranks)
    # Above each retained point the lattice is the full dimension-4 quotient.
    return n * space_flags(4, tuple(k - 1 for k in ranks if k != 1))


def beta(ranks):
    return expand(sum(
        (-1)**(len(ranks) - k) * flags(subset)
        for k in range(len(ranks) + 1)
        for subset in combinations(ranks, k)
    ))


# Theorem 4.9: complements of stable subsets of {1,2,3}, taken in {1,2,3,4}.
full = (1, 2, 3, 4)
A = beta(full)
B = sum(beta(tuple(i for i in full if i != j)) for j in (1, 2, 3))
C = beta((2, 4))

a, b, d = A.coeff(y), B.coeff(y), B.subs(y, 0)
assert expand(A - a*y) == expand(B - b*y - d) == 0
assert not C.has(y)

# D = (b*y - d)^2 + 4*y*(b*d - a*C).
# Coefficient signs certify positivity for every positive q, not just the
# chosen field order. Every feasible y is positive since q^4 > (q-1)^4.
for expr in (a, b, C, d, b*d - a*C):
    coeffs = Poly(expr, q).all_coeffs()
    assert coeffs[0] > 0 and all(v >= 0 for v in coeffs)

Q = 65537  # Prime.
a, b, c, d, h, N = (int(f.subs(q, Q)) for f in (a, b, C, d, h, N))
skeleton = N - (Q - 1)**4
lo, hi = skeleton - h, N - h
assert 0 < lo <= hi

# (b*y+d)^2/(4*a*c*y) decreases up to y=d/b and increases thereafter.
floor_y = d // b
candidates = {min(hi, max(lo, z)) for z in (floor_y, floor_y + 1)}
z = min(candidates, key=lambda v: Fraction((b*v + d)**2, 4*a*c*v))
population = h + z
A, B, C = a*z, b*z + d, c
delta = B*B - 4*A*C
assert delta == (b*z - d)**2 + 4*z*(b*d - a*C)

print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}, retained_points={population}",
    "value": f"gamma=({A},{B},{C}); B^2-4AC={delta}; "
             f"B^2/(4AC)={Fraction(B*B, 4*A*C)}",
    "construction": (
        f"Use the vector matroid over F_{Q}. Represent each projective point "
        "by its unique vector of length 5 with first nonzero entry 1. Retain "
        "all representatives having a zero coordinate, then retain the first "
        f"{population - skeleton} all-nonzero representatives in lexicographic "
        f"order on residues 0 through {Q - 1}. These vectors are the columns."
    )
}))
