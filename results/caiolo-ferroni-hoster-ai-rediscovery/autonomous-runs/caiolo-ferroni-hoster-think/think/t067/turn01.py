import json
from functools import lru_cache
from itertools import combinations
from math import isqrt

from sympy import Poly, expand, symbols

q, s, u, v = symbols("q s u v")


@lru_cache(None)
def gaussian(n, k):
    if k < 0 or k > n:
        return 0
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


# A rank-(d+1) flat spans an affine d-space. For directions parallel
# to the slices, only s levels survive. For any other direction, the
# intersection spans the d-space because it meets at least two levels.
N = {}
for d in range(4):
    parallel = gaussian(3, d)
    N[d + 1] = expand(
        parallel * s * q**(3 - d)
        + (gaussian(4, d) - parallel) * q**(4 - d)
    )


def flags(ranks):
    if not ranks:
        return 1
    count = N[ranks[0]]
    for i, j in zip(ranks, ranks[1:]):
        # Every ambient extension contains a retained point and is spanned.
        count *= gaussian(5 - i, j - i)
    return count


def beta(*ranks):
    return expand(sum(
        (-1)**(len(ranks) - k) * flags(subset)
        for k in range(len(ranks) + 1)
        for subset in combinations(ranks, k)
    ))


# Theorem 4.9: complements of stable subsets of {1,2,3} in {1,2,3,4}.
A = beta(1, 2, 3, 4)
B = beta(2, 3, 4) + beta(1, 3, 4) + beta(1, 2, 4)
C = beta(2, 4)


def positive_for_q_s_at_least_two(expr):
    shifted = Poly(expr.subs({q: u + 2, s: v + 2}), u, v)
    return shifted.nth(0, 0) > 0 and all(c >= 0 for c in shifted.coeffs())


# Certify A < U, C < V, B > L+R, and LR = UV. Since A,C are
# nonnegative flag h-numbers and L,R > 0, this gives B^2 > 4AC.
U, V = N[1] * q**6, N[2] * (q**2 + q)
L, R = N[1] * (q**5 + q**4), N[2] * q**3
assert expand(L * R - U * V) == 0
assert all(positive_for_q_s_at_least_two(e) for e in (U - A, V - C, B - L - R))

prime = 2**31 - 1
assert all(prime % d for d in range(2, isqrt(prime) + 1))
slices = (prime + 1) // 2
a, b, c = (int(e.subs({q: prime, s: slices})) for e in (A, B, C))
disc = b*b - 4*a*c

print(json.dumps({
    "violates": disc < 0,
    "parameters": f"q={prime}, s={slices}, rank=5",
    "value": f"B^2-4AC={disc}; A={a}, B={b}, C={c}",
    "construction": (
        f"Column matroid over F_{prime} of all vectors (1,t,x,y,z), "
        f"one for each integer 0 <= t < {slices} and each "
        f"(x,y,z) in F_{prime}^3."
    ),
}))
