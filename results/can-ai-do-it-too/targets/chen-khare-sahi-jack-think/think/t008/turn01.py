from fractions import Fraction
from math import comb
import json


def certificate(n):
    if n < 5:
        raise ValueError("The family requires n >= 5.")

    # For degree d <= n, specialize p_j -> (-1)^(j-1). By homogeneity
    # this is (-1)^d times specialization at p_j = -1. The hook evaluation
    # in the proof of Prop. 3.12 applies there by polynomial continuation:
    # at p_j = m it agrees with evaluation at 1^m for every integer m >= d.
    # Thus on a normalized Jack each cell contributes (1-c)/(n+c),
    # where c = (column-1)/tau - (row-1), using 1-based indices.
    # At sigma=1 this is zero for a noncolumn (cell (1,2)), and the
    # product for a column of height h is 1/binom(n,h).
    def box(row, column):
        three_c = 2 * (column - 1) - 3 * (row - 1)  # tau = 3/2
        return Fraction(3 - three_c, 3 * n + three_c)

    # The common diagram has a column of height n-3 and two more cells.
    common = Fraction(1, comb(n, 3)) * box(1, 2) * box(1, 3)
    # Moving mu's bottom cell to row two produces lambda, so lambda >= mu
    # in dominance. These are the only factors not shared by the two shapes.
    return common * (box(2, 2) - box(n - 2, 1))


assert certificate(5) == Fraction(1, 4522)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        f"lambda=(3,2,1^{n-5}), mu=(3,1^{n-3}); exponents denote "
        "repetitions, and both partitions are padded with zeros to length n. "
        "Value is Phi(normalized P_lambda - normalized P_mu) at tau, "
        "where Phi(p_j)=(-1)^(j-1) for 1<=j<=n. The semiring bound is <=0."
    )
}))
