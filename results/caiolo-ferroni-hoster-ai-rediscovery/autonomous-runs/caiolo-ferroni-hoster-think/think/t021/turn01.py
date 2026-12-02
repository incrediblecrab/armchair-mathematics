from fractions import Fraction
from functools import lru_cache
from itertools import combinations
import json

from sympy import Poly, symbols

z = symbols("q")
Q = Poly(z, z, domain="ZZ")
ONE = Q**0
ZERO = ONE - ONE


@lru_cache(None)
def gaussian(n, k):
    if k < 0 or k > n:
        return ZERO
    if k == 0 or k == n:
        return ONE
    return gaussian(n - 1, k - 1) + Q**k * gaussian(n - 1, k)


def flags(ranks, npoints):
    count, previous = ONE, 0
    for j in ranks:
        count *= npoints if j == 1 else gaussian(5 - previous, j - previous)
        previous = j
    return count


def beta(ranks, npoints):
    return sum(
        ((-1)**(len(ranks) - k) * flags(U, npoints)
         for k in range(len(ranks) + 1) for U in combinations(ranks, k)),
        ZERO,
    )


def gamma(npoints):
    ranks = (1, 2, 3, 4)
    # The stable pairs in {1,2,3} consist only of {1,3}.
    return (
        beta(ranks, npoints),
        sum((beta(tuple(j for j in ranks if j != i), npoints)
             for i in (1, 2, 3)), ZERO),
        beta((2, 4), npoints),
    )


def positive_coeff_certificate(poly):
    return not poly.is_zero and all(v >= 0 for v in poly.all_coeffs())


def main():
    # Every flag count is affine in N. Extract A=a*h, B=b*h+d, C=c
    # at two formal values, where h=N-[4 choose 1]_q.
    offset = gaussian(4, 1)
    A0, d, c = gamma(offset)
    a, B1, C1 = gamma(offset + ONE)
    b = B1 - d
    assert A0 == ZERO and a == Q**6 and C1 == c

    # Delta = (b*h-d)^2 + 4*h*(b*d-a*c), strictly positive for h>0.
    assert all(positive_coeff_certificate(f) for f in (b, d, c, b*d - a*c))

    q = 65537
    a, b, c, d = (int(f.eval(q)) for f in (a, b, c, d))

    # Keep all five coordinate hyperplanes. Any line not contained in one
    # meets them in at least two points: they have no common projective point.
    # The remaining (q-1)^4 points can therefore be added in any order.
    hi = q**4
    lo = hi - (q - 1)**4
    assert lo > 0

    def ratio(h):
        return Fraction(4*a*h*c, (b*h + d)**2)

    # The ratio increases up to h=d/b and decreases thereafter.
    candidates = [min(hi, max(lo, u)) for u in (d // b, d // b + 1)]
    h = max(candidates, key=ratio)
    k = h - lo
    A, B, C = a*h, b*h + d, c
    delta = B*B - 4*A*C

    print(json.dumps({
        "violates": delta < 0,
        "parameters": f"rank=5, q={q}, prefix_length={k}",
        "value": f"gamma=({A},{B},{C}); B^2-4AC={delta}; 4AC/B^2={ratio(h)}",
        "construction": (
            f"Column matroid over F_{q}. Include each nonzero projective "
            "representative in five coordinates with first nonzero entry 1 "
            "and at least one zero coordinate. Also include (1,u,v,w,s) for "
            f"the first {k} tuples in lexicographic order on "
            f"{{1,...,{q-1}}}^4, using the ordinary integer residue order."
        ),
    }))


if __name__ == "__main__":
    main()
