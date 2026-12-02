import json
from fractions import Fraction
from functools import lru_cache

from sympy import Poly, Symbol


def gamma(q, m):
    @lru_cache(None)
    def gaussian(n, k):
        if k < 0 or k > n:
            return 0
        if k == 0 or k == n:
            return 1
        return gaussian(n - 1, k - 1) + q**k * gaussian(n - 1, k)

    # A horizontal affine d-space survives in a retained slice. Every
    # transverse d-space is spanned by its intersections with two slices.
    flats = []
    for d in range(4):
        horizontal = gaussian(3, d)
        transverse = gaussian(4, d) - horizontal
        flats.append(m * q**(3 - d) * horizontal + q**(4 - d) * transverse)

    # Once the smallest flat is fixed, every affine superspace survives.
    h = [1]
    for mask in range(1, 16):
        ranks = [i + 1 for i in range(4) if mask & (1 << i)]
        count = flats[ranks[0] - 1]
        for a, b in zip(ranks, ranks[1:]):
            count *= gaussian(5 - a, b - a)
        h.append(count)

    # Subset inversion takes flag f to flag h. Theorem 4.9 uses the
    # complements of the stable subsets of {1,2,3}, in the full set {1,2,3,4}.
    for bit in (1, 2, 4, 8):
        for mask in range(16):
            if mask & bit:
                h[mask] -= h[mask ^ bit]
    return h[15], h[14] + h[13] + h[11], h[10]


def certify_family():
    # Every flag count is affine in m. Write q=4+u, m=1+z and certify
    # the discriminant by its monomial coefficients, not by sampling.
    u = Symbol("u")
    q = Poly(u + 4, u, domain="ZZ")
    base = gamma(q, 1)  # Polynomial continuation only; two slices are needed.
    slope = tuple(y - x for x, y in zip(base, gamma(q, 2)))
    a, b, c = base
    da, db, dc = slope
    by_z_degree = (
        b*b - 4*a*c,
        2*b*db - 4*(a*dc + da*c),
        db*db - 4*da*dc,
    )
    assert all(k >= 0 for p in by_z_degree for k in p.all_coeffs())
    assert by_z_degree[0].nth(0) > 0


if __name__ == "__main__":
    certify_family()
    q = 65537
    m = q // 2
    A, B, C = gamma(q, m)
    assert min(A, B, C) > 0
    delta = B*B - 4*A*C
    print(json.dumps({
        "violates": delta < 0,
        "parameters": f"rank=5, q={q}, retained_slices={m}",
        "value": (f"gamma=({A},{B},{C}); B^2-4AC={delta}; "
                  f"B^2/(4AC)={Fraction(B*B, 4*A*C)}"),
        "construction": (
            f"Over the prime field F_{q}, take the column matroid with one "
            f"column (1,s,a,b,c)^T for each integer 0 <= s < {m} and each "
            f"(a,b,c) in F_{q}^3, reducing entries modulo {q}."
        ),
    }))
