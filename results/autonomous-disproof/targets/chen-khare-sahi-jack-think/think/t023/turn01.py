import json
from fractions import Fraction
from math import comb


def column_gap(d):
    """Column Schur coefficient of the normalized Jack difference in n=d variables."""
    if d < 5:
        raise ValueError("The family requires d >= 5")
    tau = Fraction(3, 2)

    # In degree k <= n, specialize p_j to (-1)^(j-1). On a homogeneous
    # f this equals (-1)^k f(1^z) at z=-1, with f(1^z) continued
    # polynomially from positive integer ranks. The specialization is
    # multiplicative across factors of total degree <= n.
    #
    # At tau=1 the hook evaluation vanishes there for every noncolumn
    # Schur shape (box (1,2)), and gives 1 for an unnormalized column.
    # Thus the specialization extracts exactly the column Schur coefficient.
    #
    # For normalized Jack polynomials, divide the hook evaluation in
    # Prop. 3.12 at z=-1 by that at z=d. The hook denominators cancel;
    # distributing (-1)^k gives the following factor for each box.
    def box(i, j):
        return (i * tau - (j - 1)) / ((d - i + 1) * tau + (j - 1))

    # The common diagram is (3,1^(d-4)). Its first column contributes
    # product_{i=1}^{d-3} i/(d-i+1) = 1/binom(d,3).
    common = Fraction(1, comb(d, 3)) * box(1, 2) * box(1, 3)

    # Moving the bottom box of mu to row 2 gives lambda, so lambda > mu
    # in dominance. All other box factors are identical.
    return common * (box(2, 2) - box(d - 2, 1))


assert column_gap(5) == Fraction(1, 4522)
d = 1_000_000
value = column_gap(d)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={d}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(d-5),0^3), mu=(3,1^(d-3),0^2); exponents denote "
        "repetitions. Subtract the mu Jack from the lambda Jack, each divided "
        "by its value at 1^d. The certificate is its coefficient of s_(1^d)."
    ),
}))
