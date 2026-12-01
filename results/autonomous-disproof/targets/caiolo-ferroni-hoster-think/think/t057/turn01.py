import json
from functools import lru_cache
from itertools import combinations

from sympy import Poly, symbols

u, v = symbols("u v")
q = Poly(u + 4, u, v)
m = Poly(v + 2, u, v)


@lru_cache(None)
def gaussian(n, k):
    if k == 0 or k == n:
        return 1
    return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)


@lru_cache(None)
def flats(j):
    # Rank j means affine dimension j-1. Remove the flats lying
    # inside excluded layers. Every transverse flat is spanned
    # by its intersections with any two retained layers.
    return (q**(5 - j) * gaussian(4, j - 1)
            - (q - m) * q**(4 - j) * gaussian(3, j - 1))


@lru_cache(None)
def flags(ranks):
    if not ranks:
        return 1
    count = flats(ranks[0])
    for i, j in zip(ranks, ranks[1:]):
        # Every ambient superspace of a spanned flat is spanned.
        count *= gaussian(5 - i, j - i)
    return count


def flag_h(ranks):
    return sum((-1)**(len(ranks) - k) * flags(subset)
               for k in range(len(ranks) + 1)
               for subset in combinations(ranks, k))


# Theorem 4.9: complements of stable subsets of {1,2,3} in {1,2,3,4}.
a = flag_h((1, 2, 3, 4))
b = flag_h((2, 3, 4)) + flag_h((1, 3, 4)) + flag_h((1, 2, 4))
d = flag_h((2, 4))
D = b*b - 4*a*d

# An exact sign certificate on the whole quadrant u,v >= 0.
assert D.coeff_monomial((0, 0)) > 0 and all(c >= 0 for c in D.coeffs())

p, width = 65537, 32768
point = {u: p - 4, v: width - 2}
A, B, C, disc = (int(f.as_expr().subs(point)) for f in (a, b, d, D))
assert disc == B*B - 4*A*C
print(json.dumps({
    "violates": disc < 0,
    "parameters": f"rank=5, q={p}, m={width}",
    "value": f"gamma(t)={A}+{B}*t+{C}*t^2; discriminant={disc}",
    "construction": (
        f"Column matroid over Z/{p}Z with one column (1,t,x,y,z) "
        f"for each integer 0<=t<{width} and 0<=x,y,z<{p}."
    ),
}))
