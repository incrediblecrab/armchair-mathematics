import json
from fractions import Fraction
from math import factorial


# Write A_d and D_d for the complete-graph and cross-polytope Ehrhart
# polynomials (Examples 3.5 and 3.3). We first derive the deletion term.
#
# An integer vector of sum zero and positive mass T belongs to sP_complete
# iff T <= s: ship its positive units directly to its negative coordinates.
# After deleting a matching, a given source has at most one forbidden
# destination. By Hall's theorem the deficiency for direct shipping is the
# largest excess (source mass + forbidden destination mass - T), or zero
# if there is no positive excess: any two distinct source vertices together
# see every destination. Each leftover unit can be shipped in two steps.
# Thus a vector with T <= s is excluded iff some deleted pair has absolute
# coordinate sum > s. Two pairs cannot do so since the total is 2T <= 2s.
#
# Fix one such pair and its signs. Given the remaining vector y and l=s-T,
# the two coordinates are determined by the positive and negative masses
# of y. Their absolute sum exceeds s iff ||y||_1 + 2l < s; this inequality
# also ensures both prescribed signs are strict. Summing over y and l>=0,
# the excluded-point series for this orientation is
#   t/(1-t) * ((1+t)/(1-t))**(d-1) / (1-t**2)
#   = t*(1+t)**(d-2)/(1-t)**(d+1).
# This is 1/4 of the series for D_d - D_{d-2}. With k deleted pairs and
# two orientations per pair, H = A_d - (k/2)*(D_d - D_{d-2}).
#
# For the growth comparison, the paper's recurrences at s=-1/2 give
# D_d = binom(d,d/2)/2**d, A_d = D_d**2 for even d. The change per
# deleted edge there is D_d/(2*(d-1)).


def sequence(d, h, complete):
    # 2s+1 = (h+12i)/16. Store Gaussian integer pairs for
    # 16**j * (j!)**2 * A_j(s), or 16**j * j! * D_j(s).
    terms = [(1, 0), (h, 12)]
    for j in range(2, d + 1):
        if complete:
            a, b = 2*j - 1, (j - 1)**4
        else:
            a, b = 1, (j - 1)**2
        r, i = terms[-1]
        u, v = terms[-2]
        terms.append((a*(h*r - 12*i) + 256*b*u,
                      a*(12*r + h*i) + 256*b*v))
    return terms


def squared_modulus(d, k, h):
    a = sequence(d, h, True)[d]
    cross = sequence(d, h, False)
    f = factorial(d)
    gap = 256*d*(d - 1)
    r, i = (2*u - k*f*(v - gap*w)
            for u, v, w in zip(a, cross[d], cross[d - 2]))
    return Fraction(r*r + i*i, (2*f*f*16**d)**2)


def main():
    k = 128
    d = 2*k
    on_line = squared_modulus(d, k, 0)
    to_right = squared_modulus(d, k, 7)
    # Exact integer bins give a short certificate without rounding roots.
    b0, b1 = ((128**2 * q) // 1 for q in (on_line, to_right))
    print(json.dumps({
        "violates": on_line > to_right,
        "parameters": f"k={k} deleted pairs, dimension={d}",
        "value": (f"floor(128^2 |H(-1/2+3i/8)|^2)={b0}; "
                  f"floor(128^2 |H(-9/32+3i/8)|^2)={b1}"),
        "construction": (
            "Vertices 0 through 256; include every unordered edge except "
            "{2j,2j+1} for 0<=j<128. Take the convex hull of both signed "
            "basis differences for every included edge in Z^257."
        )
    }))


if __name__ == "__main__":
    main()
