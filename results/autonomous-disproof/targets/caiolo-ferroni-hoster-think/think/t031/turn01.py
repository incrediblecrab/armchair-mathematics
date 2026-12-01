import json
from functools import lru_cache
from itertools import combinations

from sympy import Poly, expand, symbols

q, k, u, v = symbols("q k u v")


@lru_cache(None)
def gaussian(n, d):
    if d < 0 or d > n:
        return 0
    if d == 0 or d == n:
        return 1
    return gaussian(n - 1, d - 1) + q**d * gaussian(n - 1, d)


# A rank-i flat spans an affine (i-1)-space. Every transverse space
# is spanned since k >= 2. The only missing spaces are contained in
# one of the q-k omitted layers.
W = {
    i: q**(5 - i) * gaussian(4, i - 1)
       - (q - k) * q**(4 - i) * gaussian(3, i - 1)
    for i in range(1, 5)
}


def flag(ranks):
    if not ranks:
        return 1
    count = W[ranks[0]]
    for i, j in zip(ranks, ranks[1:]):
        # Superspaces correspond to subspaces of the direction quotient.
        count *= gaussian(5 - i, j - i)
    return count


def beta(ranks):
    n = len(ranks)
    return expand(sum(
        (-1)**(n - s) * flag(subset)
        for s in range(n + 1)
        for subset in combinations(ranks, s)
    ))


# Theorem 4.9: omit a stable subset of {1,2,3} from {1,2,3,4}.
full = (1, 2, 3, 4)
A = beta(full)
B = sum(beta(tuple(i for i in full if i != j)) for j in (1, 2, 3))
C = beta((2, 4))

# Exact sign certificate: -G(-q) has positive constant term and
# nonnegative coefficients in u=q-2, v=k-2.
separator = Poly((q*B - A - q**2*C).subs({q: u + 2, k: v + 2}), u, v)
assert separator.nth(0, 0) > 0 and min(separator.coeffs()) >= 0

Q, K = 65537, 32768
a, b, c = (int(p.subs({q: Q, k: K})) for p in (A, B, C))
delta = b*b - 4*a*c
print(json.dumps({
    "violates": delta < 0,
    "parameters": f"rank=5, q={Q}, k={K}",
    "value": f"B^2-4AC={delta}; (A,B,C)=({a},{b},{c})",
    "construction": (
        f"Column matroid over Z/{Q}Z with one column (1,t,x,y,z) "
        f"for each 0 <= t < {K} and 0 <= x,y,z < {Q}."
    ),
}))
