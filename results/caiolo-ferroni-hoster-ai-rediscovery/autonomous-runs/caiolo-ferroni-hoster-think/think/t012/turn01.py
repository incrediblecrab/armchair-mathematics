import json
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

import sympy as sp

q, z = sp.symbols("q z")  # z = q^4 minus the number of deleted points


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return sp.Integer(1)
    return sp.expand(gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k))


@lru_cache(None)
def flags(ranks):
    # Every ambient subspace of dimension >= 2 is spanned by its
    # retained points, since every line in it still contains two points.
    count = sp.Integer(1)
    prev = 0
    for j in ranks:
        choices = gaussian(5 - prev, j - prev)
        if j == 1:
            choices -= q**4 - z
        count *= choices
        prev = j
    return count


def beta(ranks):
    return sp.expand(sum(
        (-1)**(len(ranks) - k) * flags(subset)
        for k in range(len(ranks) + 1)
        for subset in combinations(ranks, k)
    ))


# Theorem 4.9: omit a stable subset of {1,2,3} from the descent set.
full = (1, 2, 3, 4)
A = beta(full)
B = sp.expand(sum(beta(tuple(j for j in full if j != i)) for i in (1, 2, 3)))
C = beta((2, 4))

# Exact certificate valid before selecting q or the density:
# B^2 - 8AC = (b0 - s*z)^2 + 4*z*(b0*s - 2*q^6*C).
# Here z > 0 because A is the absolute top Mobius number of a geometric lattice.
b0, s = B.subs(z, 0), B.coeff(z)
assert A == q**6 * z and not C.has(z)
assert sp.expand(B - b0 - s*z) == 0
remainder = sp.Poly(b0*s - 2*q**6*C, q)
assert all(c >= 0 for c in remainder.all_coeffs())

Q = 65537  # prime
k = (Q + 1) // 2
# Keep the coordinate hyperplanes and k slopes v/u, including slope 0.
# Every line either lies in a coordinate hyperplane or meets them in
# at least two distinct points: the five hyperplanes have no common point.
# Normalize a deleted point to u=1 to count it exactly.
deleted = (Q - k) * (Q - 1)**3
params = {q: Q, z: Q**4 - deleted}
a, b, c = (int(f.subs(params)) for f in (A, B, C))
assert min(a, b, c) > 0
disc = b*b - 4*a*c

print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={Q}, k={k}",
    "value": (f"gamma=[{a},{b},{c}]; B^2-4AC={disc}; "
              f"B^2/(4AC)={Fraction(b*b, 4*a*c)}"),
    "construction": (
        f"In PG(4,{Q}), retain [u:v:w:y:h] if any coordinate is zero "
        f"or if u!=0 and v/u belongs to {{0,...,{k-1}}} in F_{Q}. "
        "Independence is linear independence of homogeneous representatives."
    )
}))
