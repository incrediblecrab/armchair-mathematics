import json
from collections import deque
from math import factorial


def scaled_jets(d, complete):
    """First four Taylor coefficients at zero, in dimensions d and d-2.

    For the complete graph use A_n scaled by (n!)^2 (paper, Ex. 3.5).
    For the cross polytope use C_n scaled by n! (paper, Ex. 3.3).
    Truncation is exact because neither recurrence lowers powers of s.
    """
    hist = deque([(0, 0, 0, 0), (1, 0, 0, 0)], maxlen=3)
    for n in range(1, d + 1):
        if complete:
            a, b = 2*n - 1, (n - 1)**4
        else:
            a, b = 1, (n - 1)**2
        u, v, w, z = hist[-1]
        shifted = (u, v + 2*u, w + 2*v, z + 2*w)  # (1+2s) times the jet
        hist.append(tuple(a*x + b*y for x, y in zip(shifted, hist[-2])))
    return hist[-1], hist[0]


def certificate(r):
    """Compute floor(4*p3 + 9*p1) for the complete (2,...,2)-partite graph.

    Counting formula: H = A_d - r*(C_d - C_{d-2})/2.

    Indeed, for a zero-sum lattice vector let m be its positive mass.
    In the complete graph it takes m edge steps. With parts, match positive
    units to negative units outside their own part. Hall's deficiency is
    max(0, max_B(sum_{i in B}|x_i|) - m): sources meeting two parts see
    every sink. Each unmatched unit needs one extra step via another part.
    These step bounds also hold for fractional flows, so they give the
    dilation gauge of the convex hull, not just an integer word length.

    Thus among points with m <= s a missing pair excludes exactly those
    with pair absolute mass > s. Two such exclusions cannot overlap since
    total absolute mass is 2m <= 2s. Fix the outside coordinates, of total
    absolute mass T. For a violation the pair has opposite signs, and its
    mass is 2m-T. There are two orientations and (s+T)/2 < m <= s.
    Summing first over s and then over the outside coordinates gives the
    excluded Ehrhart series per pair:
        2t / ((1-t)^2*(1+t)) * ((1+t)/(1-t))^(d-1).
    This is half the difference of the two cross-polytope series above.
    """
    d = 2*r - 1
    A, _ = scaled_jets(d, complete=True)
    C, C2 = scaled_jets(d, complete=False)
    F = factorial(d)

    # Growth calculation: the A recurrence gives the coefficients of s,s²,s³
    # in A_n/A_{n-1} as 2/n, 4*[n even]/n², 8*(-1)^(n-1)*Harmonic(n-1)/n².
    # Thus only the linear coefficient of log A_d grows without bound.
    # The dimension generating function for C_d-C_{d-2} is
    # (1+t)*exp(s*L), L=log((1+t)/(1-t)). For odd d, extracting from L,
    # L²/2 and L³/6 gives leading terms 2/d, 2*log(d)/d and log(d)²/d.
    # Expanding log(1-r*(C_d-C_{d-2})/(2*A_d)) gives the stated p3 growth.

    # Common integer scale 2*(d!)² for the four coefficients of H.
    D, x, y, z = (
        2*a - r*F*(c - d*(d-1)*b)
        for a, c, b in zip(A, C, C2)
    )
    assert D == 2*F*F  # H(0) = 1

    # H(s) = product(1 + v*s), hence p1 = [s]log H, p3 = 3*[s³]log H.
    p3_num = 3*z*D*D - 3*x*y*D + x**3
    return (4*p3_num + 9*x*D*D) // D**3


if __name__ == "__main__":
    r = 8192
    value = certificate(r)
    print(json.dumps({
        "violates": value < 0,
        "parameters": f"r={r}, vertices={2*r}, dimension={2*r-1}",
        "value": f"floor(4*p3 + 9*p1) = {value}",
        "construction": (
            f"Vertices 0 through {2*r-1}; include every unordered edge "
            f"except {{2j,2j+1}} for 0 <= j < {r}. Take the convex hull "
            "of both signed basis differences for every included edge. "
            "For the pair in (ii), delete vertex 0."
        ),
    }))
