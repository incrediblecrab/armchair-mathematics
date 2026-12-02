import json
from math import factorial


def jets(d, p, q, complete):
    """Value and first two derivatives at u=p, for degrees d and d-2."""
    assert d >= 2
    # Put s=(-1+i*u/q)/2. For the complete graph, scale H_d(s) by
    # q^d (d!)^2 i^(-d); for the cross polytope, by q^d d! i^(-d).
    # Examples 3.5 and 3.3 then both read P_j = a*u*P_{j-1} - b*P_{j-2}.
    older, prev = (1, 0, 0), (p, 1, 0)
    for j in range(2, d + 1):
        if complete:
            a, b = 2*j - 1, q*q*(j - 1)**4
        else:
            a, b = 1, q*q*(j - 1)**2
        y, dy, ddy = prev
        cur = (
            a*p*y - b*older[0],
            a*(y + p*dy) - b*older[1],
            a*(2*dy + p*ddy) - b*older[2],
        )
        if j == d:
            return cur, older
        older, prev = prev, cur


def certificate(n):
    """
    Start with K_{d+1} and delete m disjoint edges. Write A_d and C_d
    for the complete-graph and cross-polytope Ehrhart polynomials.

    In integer dilation k of the complete polytope, x has sum zero
    and positive mass M <= k: match its M positive and negative units.
    For the deleted-edge graph one also needs |x_i|+|x_j| <= k for
    every deleted pair, since each allowed edge touches it at most once.
    This suffices: in the unit matching, any positive subset spanning
    two parts sees all negative units. By Hall's deficiency formula,
    the number left unmatched on each side is therefore
        max(0, max_part(sum_part |x_i|) - M).
    Route each unmatched pair in the same part through another part.
    The resulting paths use at most k edges, so x belongs to kP.

    Two pairs cannot violate the bound since total absolute mass <= 2k.
    For one violating pair its signs are opposite. Fix the outside
    vector, of absolute mass L < k. In either orientation the two
    entries are determined by M, with (k+L)/2 < M <= k. Thus the loss
    is 2*ceil((k-L)/2) for this outside vector. Summing by k gives
        ((1+t)/(1-t))^(d-1) * 2t/((1-t)(1-t^2)),
    exactly half the difference of the C_d and C_{d-2} series.
    Consequently 2H = 2A_d - m*(C_d - C_{d-2}).
    """
    d, m = n*n, 4*n
    singles = d + 1 - 2*m
    assert d % 2 == 0 and singles >= 0

    # At the center C_d = binom(d,d/2)/2^d, A_d = C_d^2, and
    # C_{d-2}-C_d = C_d/(d-1). Thus the correction/complete ratio
    # grows as sqrt(pi/8)*m/sqrt(d). The nonalternating recurrence
    # branches at imaginary height t have powers d^(-1+2it) for A
    # and d^(-1/2+it) for C, giving the two different phase speeds.
    p, q = 3, 5  # imaginary height p/(2q) = 3/10
    A, _ = jets(d, p, q, True)
    C, C2 = jets(d, p, q, False)

    # Q(u) = 2*q^d*(d!)^2*i^(-d)*H((-1+i*u/q)/2).
    # The plus inside the parentheses accounts for i^(-2) = -1.
    scale = m * factorial(d)
    lift = q*q*d*(d-1)
    y, dy, ddy = (
        2*a - scale*(c + lift*c2) for a, c, c2 in zip(A, C, C2)
    )
    determinant = dy*dy - y*ddy
    assert y != 0

    # If all roots r of Q were real, (Q'/Q)^2-Q''/Q would equal
    # sum_r 1/(p-r)^2 >= 0, counting multiplicity. Flooring a positive
    # multiple preserves the exact test for strict negativity.
    score = (1024 * determinant) // (y*y)
    return {
        "violates": score < 0,
        "parameters": f"n={n}, d=n^2={d}, m=4n={m}, u={p}, q={q}",
        "value": f"floor(1024*(Q'^2-Q*Q'')/Q^2) at u={p}: {score}",
        "construction": (
            f"On vertices 0 through {d}, take every edge except "
            f"{{2j,2j+1}} for 0 <= j < {m}. This gives {m} pairs and "
            f"{singles} singleton parts. For (ii), delete vertex 0 "
            "from the first size-two part."
        ),
    }


if __name__ == "__main__":
    print(json.dumps(certificate(64)))
