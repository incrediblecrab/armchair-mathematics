from fractions import Fraction
import json


def jet(d, *, complete):
    """First four Taylor coefficients at zero of A_d or C_d.

    A_d is the complete-graph Ehrhart polynomial (Example 3.5);
    C_d is the cross-polytope Ehrhart polynomial (Example 3.3).
    Scale by (j!)^2 or j!, respectively, to keep the recurrences integral.
    """
    prev, cur = [0] * 4, [1, 0, 0, 0]
    for j in range(1, d + 1):
        a = 2 * j - 1 if complete else 1
        b = (j - 1) ** (4 if complete else 2)
        prev, cur = cur, [
            a * (cur[i] + (2 * cur[i - 1] if i else 0)) + b * prev[i]
            for i in range(4)
        ]
    return [Fraction(v, cur[0]) for v in cur]


def certificate(m):
    """Compute floor(4*p3 + 9*p1) for K_{2,...,2} with m parts.

    For a zero-sum lattice vector let S be its positive mass and M_B its
    l1 mass in part B. Membership in sP is equivalent to S <= s and all
    M_B <= s. Necessity follows on each edge vector, then by convexity.
    For sufficiency, match positive units to negative units across parts.
    By Hall deficiency the number left unmatched on each side is
    max(0, max_B M_B - S): supply from two parts sees all demand, and
    supply from one part misses only its own demand. Each unmatched unit
    can be routed in two edges. The total cost is therefore at most s.

    The complete graph requires only S <= s. Two distinct parts cannot
    both violate M_B <= s since their masses sum to at most 2S. Fix the
    coordinates outside one pair, with l1 mass b. A violation requires
    b < s and opposite signs in the pair. For either orientation, S fixes
    both entries uniquely, and (s+b)/2 < S <= s gives ceil((s-b)/2)
    choices. Thus the series removed for one pair is
      ((1+t)/(1-t))^(d-1) * 2t/((1-t)^2*(1+t))
        = 2t*(1+t)^(d-2)/(1-t)^(d+1).
    By the cross-polytope series this is half the series for C_d-C_{d-2}.
    Hence H = A_d - (m/2)*(C_d-C_{d-2}).

    For the growth estimate, the same recurrences give dimension series
      sum A_d(s) z^d = (1-z)^(-1-2s) * sum_j binom(s,j)^2 z^(2j),
      sum C_d(s) z^d = (1+z)^s/(1-z)^(1+s).
    At z=1 the binomial sum is Gamma(1+2s)/Gamma(1+s)^2. The leading
    coefficient asymptotics near s=0 are d^(2s)/Gamma(1+s)^2 for A_d
    and 2s*(2d)^s/(d*Gamma(1+s)) for C_d-C_{d-2}; the z=-1 terms are
    lower order. Expanding log H through s^3 gives the rates in the text.
    The certificate below uses only the exact recurrences.
    """
    d = 2 * m - 1
    h0, h1, h2, h3 = (
        a - Fraction(m, 2) * (c - b)
        for a, c, b in zip(jet(d, complete=True),
                           jet(d, complete=False),
                           jet(d - 2, complete=False))
    )
    assert h0 == 1
    # H(s) = product_rho (1 - s/rho), so Newton sums need no root finding.
    p1 = h1
    p3 = h1**3 - 3 * h1 * h2 + 3 * h3
    q = 4 * p3 + 9 * p1
    return q.numerator // q.denominator


if __name__ == "__main__":
    m = 4096
    value = certificate(m)
    print(json.dumps({
        "violates": value < 0,
        "parameters": f"m={m} pairs, d={2*m-1}",
        "value": f"floor(4*p3 + 9*p1) = {value}",
        "construction": (
            f"V=range({2*m}); join u,v iff u//2 != v//2. "
            "Take the convex hull of e_u-e_v over all ordered adjacent pairs "
            "in the integer coordinate lattice. For (ii), delete vertex 0."
        )
    }))
