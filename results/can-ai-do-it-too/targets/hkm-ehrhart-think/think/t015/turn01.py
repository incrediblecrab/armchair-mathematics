import json


def step(prev, older, k, ell, u, v):
    """Gaussian integer k*(u+iv)*prev + ell*older."""
    a, b = prev
    c, e = older
    ku, kv = k * u, k * v
    return ku * a - kv * b + ell * c, kv * a + ku * b + ell * e


def squared_value(n, x, y):
    """
    Return |4*(d!)^2*100^d*H((x+iy)/100)|^2, d=n-1.

    Lattice count: for a sum-zero vector let m be its positive mass
    and L_i its absolute mass in part i. Membership in hP is equivalent
    to m <= h and every L_i <= h. Necessity holds on each edge vector.
    For sufficiency, match positive units to negative units across parts.
    Supplies from two or more parts collectively see every demand, so
    Hall's deficiency is max(0, max_i L_i-m). Each unmatched transfer
    can use two edges instead of one, giving the required edge budget.

    Start with the clique (m <= h). At most one pair can violate L_i <= h,
    since sum_i L_i = 2m. Its entries must have opposite signs. Fix their
    orientation, the vector w outside the pair, and r=h-m >= 0. The pair
    entries are then forced by the positive and negative mass totals;
    they violate the bound exactly when h >= 1+2r+||w||_1. Summing over
    r and w gives the removed Ehrhart series for this orientation:
        t/(1-t)/(1-t^2) * ((1+t)/(1-t))^(n-2).
    This is 1/4 the difference of the dimension d and d-2 cross-polytope
    series. There are n forbidden orientations, so 4H = 4A_d - n D_d,
    where D_j = C_j - C_{j-2} (negative indices contribute zero).
    """
    q = 100
    u, v = q + 2 * x, 2 * y  # q*(2s+1)
    a0 = b0 = (1, 0)
    a1 = b1 = (u, v)

    # Store A_j and D_j scaled by (j!)^2*q^j. For A use Example 3.5.
    # For D, the cross-polytope recurrence gives the dimension generating
    # function (1+z)^(s+1)/(1-z)^s after multiplication by 1-z^2.
    # Hence j D_j = (2s+1) D_{j-1} + (j-3) D_{j-2}.
    for j in range(2, n):
        w = (j - 1) ** 2 * q ** 2
        a0, a1 = a1, step(a1, a0, 2 * j - 1, w * (j - 1) ** 2, u, v)
        b0, b1 = b1, step(b1, b0, j, w * j * (j - 3), u, v)

    re = 4 * a1[0] - n * b1[0]
    im = 4 * a1[1] - n * b1[1]
    return re * re + im * im


n = 2 ** 14
left = squared_value(n, -22, 23)
right = squared_value(n, -20, 23)
assert left > 0
ratio_floor = right // left  # The common positive scale cancels.
print(json.dumps({
    "violates": ratio_floor == 0,
    "parameters": f"{n} vertices, {n // 2} parts of size 2",
    "value": f"floor(|H((-20+23i)/100)|^2 / |H((-22+23i)/100)|^2) = {ratio_floor}",
    "construction": (
        f"Vertices 0 through {n-1}; parts {{2j,2j+1}} for 0 <= j < {n//2}. "
        "Join every two vertices in different parts. Take the convex hull "
        "of both signed coordinate differences for each edge in the vertex lattice."
    ),
}))
