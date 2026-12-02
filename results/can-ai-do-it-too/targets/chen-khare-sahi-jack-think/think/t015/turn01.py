import json
from fractions import Fraction as Q
from math import comb

ALPHA = Q(3, 4)  # 1/tau


def normalized_phi(n, height, extra_cells):
    """Phi(P_nu) / P_nu(1^n), with one full column and the listed extra cells.

    For homogeneous degree d <= n, Phi(f) = (-1)^d f(1^z)|_{z=-1}:
    rank specialization sends every p_j to z, and changing the sign of
    every variable then sends p_j to (-1)^(j-1) at z=-1. The stable
    degree-d Jack is the same at all integer ranks >= d by (2.8)-(2.10).

    The hook evaluation in the proof of Proposition 3.12 is polynomial
    in z. Taking its ratio at z=-1 and z=n cancels the hook denominators.
    Including (-1)^d gives the cell factor used below. In column one
    the product is height! / n-falling-height = 1/binom(n,height).
    """
    value = Q(1, comb(n, height))
    for i, j in extra_cells:  # one-based row and column
        offset = ALPHA * (j - 1)
        value *= (i - offset) / (n - i + 1 + offset)
    return value


def certificate(n):
    if n < 5:
        raise ValueError("the family requires n >= 5")

    # Move the last box of mu's first column to (2,2). This raises every
    # prefix sum from row 2 through row n-3 by one and preserves size.
    top = ((1, 2), (1, 3))
    mu = normalized_phi(n, n - 2, top)
    lam = normalized_phi(n, n - 3, top + ((2, 2),))

    # Both retain the negative (1,3) factor. At rank n = degree the
    # transfer suppresses the magnitude by a factor of order n^-2.
    assert mu < 0 and lam / mu == Q(15, (n - 2) * (4 * n - 1))
    return lam - mu


# At alpha=1 the (1,2) factor is zero, so Phi of any nonzero
# normalized Schur difference is <= 0: its upper shape is not a column.
# All normalized Schur polynomial factors have Phi >= 0. Thus a product
# with exactly one difference has Phi <= 0. Homogeneity lets us use only
# degree-n products, and the width and evaluation-at-ones arguments above
# force exactly one difference in each nonzero product for this target.
assert certificate(5) == Q(7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=degree={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3), mu=(3,1^(n-3),0^2); "
        "J_nu=P_nu(x;tau)/P_nu(1^n;tau). "
        "Value is Phi(J_lambda-J_mu), Phi(p_j)=(-1)^(j-1). "
        "Schur-semiring membership for this target requires value <= 0."
    )
}))
