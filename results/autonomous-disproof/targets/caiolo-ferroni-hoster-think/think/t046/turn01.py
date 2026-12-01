import json
from functools import lru_cache
from itertools import combinations

import sympy as sp

q, m = sp.symbols("q m")


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return 1
    return sp.expand(gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k))


# A rank-j flat is the intersection with an affine (j-1)-plane.
# Every plane transverse to the slices is spanned by its intersection:
# two retained parallel sections already span it. Among planes parallel
# to the slices, precisely those in the q-m omitted slices are lost.
N = {}
for j in range(1, 5):
    k = j - 1
    N[j] = sp.expand(q**(4 - k) * gaussian(4, k)
                     - (q - m) * q**(3 - k) * gaussian(3, k))


@lru_cache(None)
def flags(ranks):
    if not ranks:
        return 1
    count = N[ranks[0]]
    for i, j in zip(ranks, ranks[1:]):
        # Every ambient superplane of a retained flat is retained.
        count *= gaussian(5 - i, j - i)
    return sp.expand(count)


def beta(ranks):
    return sp.expand(sum(
        (-1)**(len(ranks) - k) * flags(subset)
        for k in range(len(ranks) + 1)
        for subset in combinations(ranks, k)
    ))


# Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
A = beta((1, 2, 3, 4))
B = beta((2, 3, 4)) + beta((1, 3, 4)) + beta((1, 2, 4))
C = beta((2, 4))

# Exact family-wide certificate: -G(-q) has positive constant term
# and nonnegative coefficients in u=q-2 and v=m-2.
u, v = sp.symbols("u v")
witness = sp.Poly((-A + q*B - q**2*C).subs({q: u + 2, m: v + 2}), u, v)
assert witness.coeff_monomial((0, 0)) > 0
assert all(c >= 0 for c in witness.coeffs())

Q = 2**20
a, b, c = (int(f.subs({q: Q, m: Q // 2})) for f in (A, B, C))
delta = b*b - 4*a*c
print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}, m={Q // 2}",
    "value": f"B^2-4AC={delta}; (A,B,C)=({a},{b},{c})",
    "construction": "Vector matroid over K=GF(2^20) of all columns "
                    "(1,z1,z2,z3,z4) with zi in K and "
                    "sum(z1^(2^j) for j=0,...,19)=0 in K."
}))
