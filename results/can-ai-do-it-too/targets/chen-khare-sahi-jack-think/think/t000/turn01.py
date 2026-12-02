import json
from fractions import Fraction as Q
from math import comb


def certificate(n):
    if n < 5:
        raise ValueError("The family starts at n=5.")
    alpha = Q(3, 4)

    # In degree n the power sums p_1,...,p_n are independent generators.
    # Substituting p_r=m gives evaluation at 1_m for integers m>=n.
    # The paper's hook-content formula therefore extends polynomially to
    # m=-1. Applying x -> -x then gives L(p_r)=(-1)^(r-1).
    # Thus L(P_shape / P_shape(1_n)) is the product of these box factors,
    # with content c=alpha*(column-1)-(row-1), using 1-based indices.
    def box(c):
        return (Q(1) - c) / (n + c)

    # At alpha=1, box(1)=0 kills every noncolumn; a column of height h
    # has value 1/binom(n,h). A nonzero dominance difference has noncolumn
    # top shape, so its lex-leading monomial has first exponent at least 2.

    # Common diagram: (3,1^(n-4)). Its column of height n-3 contributes
    # 1/binom(n,3); its remaining two boxes have contents alpha, 2*alpha.
    common = Q(1, comb(n, 3)) * box(alpha) * box(2 * alpha)

    # Move the last box of mu's first column to row 2 to obtain lambda.
    L_lambda = common * box(alpha - 1)  # added box (2,2)
    L_mu = common * box(3 - n)         # added box (n-2,1)
    return L_mu - L_lambda             # must be nonnegative in the semiring


assert certificate(5) == -Q(7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3), mu=(3,1^(n-3),0^2); "
        "J_shape=P_shape(x;4/3)/P_shape(1_n;4/3); "
        "L is the algebra specialization p_r -> (-1)^(r-1) for 1<=r<=n; "
        "value=-L(J_lambda-J_mu)."
    )
}))
