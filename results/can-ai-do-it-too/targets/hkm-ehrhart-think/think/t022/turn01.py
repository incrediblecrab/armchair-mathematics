import json
from math import factorial


def norm_squared(d, p, q, D):
    """Return |4 (d!)^2 D^d H((p+iq)/D)|^2, an integer."""
    u, v = D + 2*p, 2*q  # u+iv = D(2s+1)

    # A lattice point of sP for the complete graph has coordinate sum
    # zero and total positive mass M <= s. After deleting a matching,
    # there is one more condition per deleted pair: its absolute mass
    # L must be <= s. Indeed, matching positive units to negative units
    # takes M edges if no part has L > M (Hall's condition). If a part
    # has L > M, match all outside units to that part; its remaining
    # L-M units each take two edges via an outside vertex. The minimum
    # cost is then L, since an edge touches the part at most once.
    #
    # Two pairs cannot both violate L <= s since total mass is 2M <= 2s.
    # In a violating pair the signs are opposite. Fix their orientation
    # and the other d-1 coordinates, of absolute mass r. For each integer
    # M <= s with 2M-r > s the missing coordinates are uniquely determined.
    # Thus for r <= s there are ceil((s-r)/2) excluded points. Summing
    # over r gives the series for this one orientation:
    #
    # ((1+t)/(1-t))^(d-1) * t/((1-t)(1-t^2))
    #     = (series(C_d) - series(C_{d-2}))/4,
    #
    # where C_k is the cross-polytope Ehrhart polynomial (Example 3.3).
    # With d/2 pairs and two orientations, the graph polynomial is
    # H = A_d - d(C_d-C_{d-2})/4, where A_d is Example 3.5.
    # The C recurrence rewrites this as
    # 4H = 4A_d + C_{d-2} - (2s+1) C_{d-1}.

    def scaled(n, complete):
        # Examples 3.5 and 3.3, respectively, scaled in degree k by
        # (k!)^2 D^k for A_k and k! D^k for C_k.
        old, cur = (1, 0), (u, v)
        for k in range(2, n + 1):
            a = 2*k - 1 if complete else 1
            b = D*D * (k - 1)**(4 if complete else 2)
            x, y = cur
            old, cur = cur, (a*(u*x - v*y) + b*old[0],
                             a*(v*x + u*y) + b*old[1])
        return cur, old

    (ax, ay), _ = scaled(d, True)
    (cx, cy), (bx, by) = scaled(d - 1, False)
    f = d * factorial(d)
    g = (d - 1) * D*D
    x = 4*ax + f*(g*bx - (u*cx - v*cy))
    y = 4*ay + f*(g*by - (v*cx + u*cy))
    return x*x + y*y


d = 4096
left = norm_squared(d, -18, 17, 64)
right = norm_squared(d, -14, 17, 64)
assert left > 0
ceiling = (16*right + left - 1) // left

print(json.dumps({
    "violates": right < left,
    "parameters": "d=4096; 2048 parts of size 2 and one part of size 1",
    "value": ("ceil(16*|H((-14+17i)/64)|^2 / |H((-18+17i)/64)|^2) = "
              + str(ceiling)),
    "construction": ("Vertices 0 through 4096. Include every unordered pair "
                     "of distinct vertices except {2j,2j+1} for 0<=j<2048. "
                     "For the comparison in (ii), delete vertex 0.")
}))
