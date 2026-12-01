import json
from fractions import Fraction


def jets(d, complete, t):
    """Value and first two derivatives at t, in degrees d and d-2."""
    # Rotate each degree j by i^(-j) H_j(-1/2 + i*t).
    # Examples 3.5 and 3.3 then give r_j = a*t*r_(j-1) - b*r_(j-2).
    older = (1, 0, 0)
    old = (2 * t, 2, 0)
    for j in range(2, d + 1):
        if complete:
            a = Fraction(2 * (2 * j - 1), j * j)
            b = Fraction((j - 1) ** 2, j * j)
        else:
            a = Fraction(2, j)
            b = Fraction(j - 1, j)
        v, w, z = old
        new = (a * t * v - b * older[0],
               a * (v + t * w) - b * older[1],
               a * (2 * w + t * z) - b * older[2])
        if j == d:
            return new, older
        older, old = old, new


def main():
    n = 32
    d, m = n * n, 4 * n
    t = Fraction(1, 3)

    # Why the edge corrections are exact:
    # For sum(x)=0 let M be its total positive mass. In the complete graph
    # this mass can be paired directly with the negative mass, so M <= s
    # describes sP. With a matching deleted, a doubleton of absolute mass
    # X adds the constraint X <= s: each allowed edge touches it at most once.
    # These constraints suffice. In matching positive to negative units,
    # Hall deficiency is max(0, max(X-M)): a supply set meeting two parts
    # sees all demands. Unmatched units in one part cost two edges via any
    # outside vertex. Thus the minimum edge cost is max(M, max X).
    #
    # At M <= s at most one doubleton can violate X <= s, since sum |x|=2M.
    # Fix the other d-1 coordinates y. A violating pair has opposite signs
    # and X = 2M - ||y||_1. Each integer (s+||y||_1)/2 < M <= s gives
    # exactly two choices, one per orientation. Summing over y gives the
    # excluded Ehrhart series per pair:
    #   ((1+z)/(1-z))^(d-1) * 2z/((1-z)(1-z^2))
    #   = (HS_cross,d - HS_cross,d-2)/2.
    # After rotation the degree-(d-2) term changes sign relative to degree d.
    A, _ = jets(d, True, t)
    B, B2 = jets(d, False, t)
    F, F1, F2 = (a - Fraction(m, 2) * (b + c)
                 for a, b, c in zip(A, B, B2))

    # For a real-rooted F, (F'^2-F*F'')/F^2 = sum_r 1/(t-r)^2
    # away from roots, and F'^2-F*F'' is nonnegative at roots as well.
    # Flooring preserves the strict negativity test and keeps the exact
    # certificate compact.
    q = d * d * (F1 * F1 - F * F2)
    certificate = q.numerator // q.denominator
    print(json.dumps({
        "violates": certificate < 0,
        "parameters": f"n={n}, d=n^2={d}, m=4n={m}, t={t}",
        "value": f"floor(d^2 * (F'^2 - F*F'')) = {certificate}",
        "construction": (
            f"On vertices 0 through {d}, take every unordered edge except "
            f"{{2j,2j+1}} for 0 <= j < {m}. Use both orientations of every "
            "retained edge to form the symmetric edge polytope."
        )
    }))


if __name__ == "__main__":
    main()
