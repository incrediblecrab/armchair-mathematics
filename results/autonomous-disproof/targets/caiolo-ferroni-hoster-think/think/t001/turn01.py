import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, symbols


def gamma(q, n):
    @lru_cache(None)
    def gaussian(d, k):
        if k == 0 or k == d:
            return 1
        return gaussian(d - 1, k - 1) + q**k * gaussian(d - 1, k)

    # Every ambient flat of rank >= 2 is spanned. For a flag using
    # rank 1, fix one of the n retained points and count in its quotient.
    h = []
    for mask in range(16):
        point = mask & 1
        count = n if point else 1
        dim = 5 - point
        for rank in (4, 3, 2):
            if mask & (1 << (rank - 1)):
                k = rank - point
                count *= gaussian(dim, k)
                dim = k
        h.append(count)

    # Flag f -> flag h by inclusion-exclusion; then Theorem 4.9.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return h[15], h[14] + h[13] + h[11], h[10]


def point_counts(q):
    total = sum(q**i for i in range(5))
    # A line not contained in a coordinate hyperplane meets all five.
    # Those hits cannot all coincide, since the five have no common point.
    mandatory = total - (q - 1)**4
    return total, mandatory


def certify_family():
    z = symbols("z")
    # Formal evaluations recover A=a0+a*n and B=b0+b*n; C is constant in n.
    a0, b0, c = gamma(z, 0)
    a1, b1, _ = gamma(z, 1)
    a, b = a1 - a0, b1 - b0
    v = a*b0 - b*a0

    # a^2 (B^2 - 8AC) = (bA - v)^2 + 4A (bv - 2a^2 C).
    # Certify strict positivity by coefficients, not sampled field sizes.
    _, mandatory = point_counts(z)
    min_a = a0 + a*mandatory
    for expr in (a, c, min_a.subs(z, z + 1), b*v - 2*a*a*c):
        coeffs = Poly(expr, z).all_coeffs()
        assert coeffs[0] > 0 and min(coeffs) >= 0


def main():
    certify_family()
    q = 65537
    total, mandatory = point_counts(q)
    n = total // 2
    assert mandatory <= n <= total
    A, B, C = gamma(q, n)
    D = B*B - 4*A*C
    R = Fraction(B*B, 4*A*C)
    print(json.dumps({
        "violates": D < 0,
        "parameters": f"q={q}, retained points={n} of {total}",
        "value": f"gamma=({A},{B},{C}); B^2-4AC={D}; B^2/(4AC)={R}",
        "construction": (
            f"Column matroid over F_{q}. Represent projective points by "
            f"5-tuples of residues 0 through {q-1} with first nonzero entry 1. "
            "Take every such tuple having a zero coordinate, then the "
            f"lexicographically first {n-mandatory} all-nonzero tuples."
        )
    }))


if __name__ == "__main__":
    main()
