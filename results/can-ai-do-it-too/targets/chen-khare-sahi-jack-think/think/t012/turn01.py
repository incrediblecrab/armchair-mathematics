import json
from fractions import Fraction as Q
from math import comb


def certificate(n):
    if n < 5:
        raise ValueError("The family requires n >= 5.")

    # For |rho| <= n, L(P_rho) is (-1)^|rho| times P_rho(1^N)
    # continued polynomially to N=-1: at 1^N every p_k equals N.
    # The hook-content evaluation in Prop. 3.12 therefore gives
    # L(P_rho / P_rho(1^n)) as the product over cells (i,j) of
    #   (i - alpha*(j-1)) / (n-i+1 + alpha*(j-1)).
    # At alpha=1 this vanishes for every noncolumn (cell (1,2)),
    # and equals 1/binom(n,d) for a normalized column of degree d.
    #
    # For 1/2 < alpha < 1 only cell (1,3) has negative numerator
    # in width three. Choose alpha=3/4 to maximize the leading
    # magnitude factor (1-alpha)*(2*alpha-1).
    alpha = Q(3, 4)

    # mu has a column of height n-2, contributing 1/binom(n,2),
    # and two more cells, (1,2) and (1,3).
    mu = ((1 - alpha) * (1 - 2 * alpha)
          / (comb(n, 2) * (n + alpha) * (n + 2 * alpha)))

    # Moving (n-2,1) to (2,2) gives lambda and certifies dominance.
    # All other cell factors cancel in the ratio.
    lam = mu * Q(3, n - 2) * (2 - alpha) / (n - 1 + alpha)
    return lam - mu


assert certificate(5) == Q(7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3), mu=(3,1^(n-3),0^2); "
        "exponents denote repetitions. Value is L of the normalized "
        "tau-Jack difference, with L(p_k)=(-1)^(k-1) for 1<=k<=n."
    )
}))
