import json
from itertools import count, islice
from math import factorial


def jets(power, x):
    """Value and first two x-derivatives, in increasing dimension n.

    The polynomial is (n!)^power * 8^n * i^(-n) * H_n(-1/2+i*x/16).
    Power 1 uses the cross-polytope recurrence (Example 3.3);
    power 2 uses the complete-graph recurrence (Example 3.5).
    """
    old, cur = (0, 0, 0), (1, 0, 0)
    yield cur
    for n in count(1):
        a = 1 if power == 1 else 2*n - 1
        b = 64 * (n - 1)**(2*power)
        v, p, q = cur
        old, cur = cur, (
            a*x*v - b*old[0],
            a*(v + x*p) - b*old[1],
            a*(2*p + x*q) - b*old[2],
        )
        yield cur


def main():
    m = 64
    d, r = m*m, 3*m

    # Write A_d and C_d for the complete-graph and cross-polytope
    # polynomials. We claim H_G = A_d - r*(C_d - C_{d-2})/2.
    #
    # For a zero-sum integer vector z, let h be its total positive mass.
    # In the complete graph, z belongs to sP iff h <= s: match positive
    # units to negative units. Deleting a matching adds exactly the
    # constraints |z_u|+|z_v| <= s for its deleted pairs {u,v}.
    # Necessity holds on each allowed edge vector. For sufficiency, in
    # the unit matching any two distinct source vertices jointly see all
    # sinks. Thus Hall's maximum deficit comes from a single source and
    # equals the excess over h of an opposite-sign deleted pair, or zero
    # if none has excess. Route each unmatched unit in two steps instead
    # of one. The resulting total cost is at most s.
    #
    # Among points with h <= s, two disjoint pairs cannot both violate
    # their constraints, since the total l1 norm is 2h. For one violating
    # pair, fix its orientation and the other coordinates, of l1 norm L.
    # The pair magnitudes are determined by h, and their sum is 2h-L.
    # Hence there is one excluded point for each integer (s+L)/2 < h <= s
    # when L < s, and none otherwise. Summing over both orientations gives
    # defect series 2t/(1-t^2) * HS(C_{d-1}), precisely half the difference
    # HS(C_d)-HS(C_{d-2}) by HS(C_j)=(1+t)^j/(1-t)^(j+1).

    x = 5
    A = next(islice(jets(2, x), d, None))
    C_lo, _, C = islice(jets(1, x), d-2, d+1)

    # Put all three jets on the scale (d!)^2 * 8^d * i^(-d).
    # The i^(-d) rotation reverses the sign of the dimension d-2 term.
    scale = r * factorial(d) // 2
    v, p, q = (
        a - scale*(c + 64*d*(d-1)*lo)
        for a, c, lo in zip(A, C, C_lo)
    )

    # For real-rooted F and F(x) != 0, (F'^2-F*F'')/F^2 is the sum
    # of 1/(x-root)^2 over roots with multiplicity. Flooring preserves
    # the test for strict negativity and gives a compact exact integer.
    assert v != 0
    certificate = (p*p - v*q) // (v*v)
    print(json.dumps({
        "violates": certificate < 0,
        "parameters": f"m={m}, d=m^2={d}, r=3m={r}",
        "value": f"floor((F'(5)^2-F(5)*F''(5))/F(5)^2) = {certificate}",
        "construction": (
            f"Vertices 0 through {d}; all unordered edges except "
            f"{{2j,2j+1}} for 0 <= j < {r}. "
            "F(X)=i^(-d)*H_G(-1/2+i*X/16)."
        ),
    }))


if __name__ == "__main__":
    main()
