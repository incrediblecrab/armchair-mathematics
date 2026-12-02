import json
from math import comb, factorial


def h_star(d, k):
    """Ehrhart numerator for K_(d+1) with k disjoint edges deleted.

    Write p for the total positive mass of a zero-sum lattice vector x.
    In the complete graph exactly p unit edge moves suffice. After deleting
    a matching, direct moves still suffice unless a deleted pair has opposite
    masses a,b with a+b>p: this is Hall's condition, since any two distinct
    sources together reach every sink. For such a pair, match all outside
    masses directly and detour the remaining a+b-p units via a third vertex.
    Exactly a+b moves are needed: each move touches at most one of the pair.

    Thus among points with p<=m, a deleted pair excludes exactly those with
    a+b>m. These exclusions are disjoint since the total absolute mass is 2p.
    For fixed p and orientation, the other d-1 coordinates can be any vector
    of absolute mass <=2p-m-1: they uniquely determine a and b by balance.
    Summing over p gives cross-polytope counts at m-1,m-3,... . Hence one
    pair subtracts the series
        2t/(1-t^2) * (1+t)^(d-1)/(1-t)^d.
    Over denominator (1-t)^(d+1), subtract its numerator from the complete
    graph numerator of Example 3.5.
    """
    return [
        comb(d, j) ** 2
        - (2 * k * comb(d - 2, j - 1) if 0 < j < d else 0)
        for j in range(d + 1)
    ]


def squared_numerator(h, u, v, q):
    """Return |q^d d! H((u+iv)/q)|^2 as an integer."""
    d = len(h) - 1
    # Start with q^d d! binom(s+d,d), represented by two integers.
    r, i = 1, 0
    for ell in range(1, d + 1):
        a = u + q * ell
        r, i = a * r - v * i, v * r + a * i

    real = imag = 0
    for j, weight in enumerate(h):
        real += weight * r
        imag += weight * i
        if j == d:
            break

        # Shift binom(s+d-j,d) to binom(s+d-j-1,d) by replacing one
        # Gaussian-integer factor in the product. Both divisions are exact.
        a = u + q * (d - j)
        norm = a * a + v * v
        x, rem_x = divmod(a * r + v * i, norm)
        y, rem_y = divmod(a * i - v * r, norm)
        assert rem_x == rem_y == 0
        b = u - q * j
        r, i = b * x - v * y, v * x + b * y

    return real * real + imag * imag


d = 1024
k = d // 2
h = h_star(d, k)
den_sq = (16**d * factorial(d)) ** 2
left = squared_numerator(h, -5, 5, 16)
right = squared_numerator(h, -4, 5, 16)

# Exact integer bins give a short certificate without printing huge rationals.
left_bin = 256**2 * left // den_sq
right_bin = 256**2 * right // den_sq
print(json.dumps({
    "violates": left > right,
    "parameters": f"d={d}, deleted matching size={k}",
    "value": (
        f"floor(256^2 |H((-5+5i)/16)|^2)={left_bin}; "
        f"floor(256^2 |H((-4+5i)/16)|^2)={right_bin}"
    ),
    "construction": (
        "Vertices 0,...,1024. Include every unordered edge except "
        "{2j,2j+1} for 0<=j<512. Take the convex hull of both signed "
        "basis differences for every included edge in Z^1025. "
        "For part (ii), delete vertex 0 from its size-two part."
    ),
}))
