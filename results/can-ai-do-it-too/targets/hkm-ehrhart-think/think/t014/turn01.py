import json


def scaled_jets(d, cross):
    """First four Taylor coefficients at zero, scaled in degree j by (j!)^2.
    Return the jets in degrees d and d-2.
    """
    assert d >= 2
    older = (1, 0, 0, 0)
    prev = (1, 2, 0, 0)

    for j in range(2, d + 1):
        # Paper Examples 3.3 and 3.5, after factorial scaling:
        # F_j = a*(1+2s)*F_{j-1} + b*F_{j-2}.
        if cross:
            a, b = j, j * (j - 1)**3
        else:
            a, b = 2*j - 1, (j - 1)**4

        p0, p1, p2, p3 = prev
        product = (p0, p1 + 2*p0, p2 + 2*p1, p3 + 2*p2)
        nxt = tuple(a*x + b*y for x, y in zip(product, older))
        if j == d:
            return nxt, older
        older, prev = prev, nxt


def matching_graph_jet(d, m):
    """
    Let A_d be the complete-graph polynomial and C_d the cross-polytope
    polynomial. For a complete graph minus m disjoint edges we have
        H = A_d - (m/2)*(C_d - C_{d-2}).

    Indeed, for an integer vector x of sum zero let T be its total positive
    mass. The full graph requires T <= s. A missing edge uv adds exactly
    the constraint |x_u-x_v| <= s. To see sufficiency, match the T supply
    units to the T demand units. A supply vertex forbids only its missing
    partner, and two distinct supply vertices together reach every demand.
    By Hall's deficiency formula the number requiring a two-edge route is
    max(0, max_uv |x_u-x_v| - T). Necessity follows since each allowed
    edge vector has T=1 and changes x_u-x_v by at most one.

    Inside T <= s the cuts for distinct missing edges are disjoint, since
    ||x||_1 <= 2s. For one violated edge orient its endpoints as positive
    and negative, let z be the other d-1 coordinates, and put j=s-T.
    The two endpoint magnitudes are s-j-sum(z^+) and s-j-sum(z^-), where
    z^- denotes the negative magnitudes. Thus the violation is equivalent
    to ||z||_1 + 2j < s. Counting both orientations gives the cut series
        2*t/(1-t)/(1-t^2) * ((1+t)/(1-t))^(d-1),
    exactly half the difference of the series for C_d and C_{d-2}.

    For the growth estimate, the cross recurrence gives
      sum_d (C_d-C_{d-2}) z^d = (1+z)*exp(s*log((1+z)/(1-z))).
    Its j-th s-derivative at zero has z^d coefficient asymptotic to
    (2j/d)*(log d)^(j-1), j=1,2,3, by convolution of the odd harmonic
    series. For log A_d the first derivative is twice the d-th harmonic
    number; differentiating its recurrence gives successive increments
    4*(-1)^d/d^2 and O((1+log d)/d^2) for the second and third derivatives.
    The certificate itself uses no asymptotic approximations.
    """
    full, _ = scaled_jets(d, cross=False)
    cross, lower = scaled_jets(d, cross=True)
    rescale = (d * (d - 1))**2
    return tuple(2*a - m*(c - rescale*b)
                 for a, c, b in zip(full, cross, lower))


def main():
    m = 5000
    d = 2*m - 1
    h0, h1, h2, h3 = matching_graph_jet(d, m)
    assert h0 > 0 and h1 > 0

    # h_j = 2*(d!)^2 * [s^j]H(s); the common scale cancels.
    # L'(0) = sum w and L'''(0) = 2 sum w^3, counting multiplicities.
    numerator = 12*h3*h0**2 - 12*h1*h2*h0 + 4*h1**3
    denominator = h1*h0**2
    score = numerator // denominator

    print(json.dumps({
        "violates": score < -9,
        "parameters": f"m={m}, d={d}",
        "value": f"floor(2*(log H)'''(0)/(log H)'(0)) = {score}",
        "construction": (
            "Vertices 0 through 9999; parts {2j,2j+1} for 0 <= j < 5000. "
            "Join every two vertices in different parts. For clause (ii) "
            "compare with the induced graph after deleting vertex 0."
        ),
    }))


if __name__ == "__main__":
    main()
