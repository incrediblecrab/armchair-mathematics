import json


def jets(d, x, cross):
    """Value and first two derivatives at x, for degrees d and d-2.

    Use the paper's Examples 3.3 and 3.5 (cross polytope C or complete
    graph A). For either polynomial H_j the integer normalization is
        U_j(x) = 8^j (j!)^2 i^(-j) H_j(-1/2 + ix/16).
    The recurrences become U_j = a*x*U_{j-1} - b*U_{j-2}.
    """
    old, cur = (0, 0, 0), (1, 0, 0)
    for j in range(1, d + 1):
        if cross:
            a, b = j, 64 * j * (j - 1)**3
        else:
            a, b = 2*j - 1, 64 * (j - 1)**4
        v, p, q = cur
        nxt = (a*x*v - b*old[0],
               a*(v + x*p) - b*old[1],
               a*(2*p + x*q) - b*old[2])
        prev2, old, cur = old, cur, nxt
    return cur, prev2


def main():
    n = 64
    d, m, x = n*n, 3*n, 5

    # Delete m disjoint edges from K_{d+1}. For a zero-sum lattice vector
    # let S be its positive mass. Membership in sP requires S <= s and
    # l1-mass <= s on each deleted pair: each edge vector satisfies both
    # bounds at s=1. These bounds suffice. Match positive to negative units:
    # any two distinct positive coordinates together see all negative units.
    # Thus Hall deficiency is zero unless an opposite-sign deleted pair of
    # masses a,b forces a+b-S unmatched units. Route those in two hops.
    # At most one pair can exceed S, since total l1-mass is 2S.
    #
    # For one pair, fix exterior positive and negative masses p,q. Up to
    # orientation, the obstructing entries are q+h,-p-h with h>=1. Relative
    # to the complete graph this loses exactly dilations p+q+h,...,p+q+2h-1.
    # Summing over the d-1 exterior coordinates, the lost series is
    #   2*((1+t)/(1-t))^(d-1) * sum_{h>=1}(t^h-t^(2h))/(1-t)
    #   = 2*t*(1+t)^(d-2)/(1-t)^(d+1).
    # This is half the difference of the cross-polytope series in dimensions
    # d and d-2. The cuts are disjoint, hence H = A_d - m*(C_d-C_{d-2})/2.
    A, _ = jets(d, x, cross=False)
    C, C2 = jets(d, x, cross=True)

    # Rotation contributes i^(-2)=-1 to the lower-degree term.
    # The resulting jet is that of 2*8^d*(d!)^2*F, since d=0 mod 4.
    scale = 64 * d*d * (d-1)**2
    f, fp, fpp = (2*a - m*(c + scale*b) for a, c, b in zip(A, C, C2))

    # For real zeros r, (F'^2-F*F'')/F^2 = sum_r 1/(x-r)^2 off the zeros.
    value = (fp*fp - f*fpp) // (f*f)
    print(json.dumps({
        "violates": value < 0,
        "parameters": f"n={n}, d=n^2={d}, m=3n={m}, x={x}",
        "value": f"floor((F'^2-F*F'')/F^2) at x={x}: {value}",
        "construction": (
            f"On vertices 0 through {d}, join every distinct pair except "
            f"{{2j,2j+1}} for 0 <= j < {m}. Take the convex hull of both "
            f"signed basis differences for every edge in Z^{d+1}. "
            "For clause (ii), delete vertex 0 from its doubleton part."
        )
    }))


if __name__ == "__main__":
    main()
