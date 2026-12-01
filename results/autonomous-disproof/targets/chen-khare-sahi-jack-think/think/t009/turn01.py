import json
from fractions import Fraction
from math import comb


def certificate(n):
    """
    Phi is the algebra homomorphism on p_1,...,p_n specified above.
    In degree d <= n, Phi(P) is (-1)^d times P(1^z) evaluated at
    z = -1: specialization at 1^z sends every power sum to z, and
    negating the variables multiplies p_r by (-1)^r. The hook formula
    in the proof of Proposition 3.12 is polynomial in z, so it applies
    at -1. Dividing by P(1^n) cancels every hook denominator, leaving
    the product of box(i,j) below.

    At alpha = 1 (Schur), box(1,2) is zero, while every first-column
    factor is positive. Thus Phi is nonnegative on normalized Schurs
    and nonpositive on strict normalized Schur differences: the upper
    shape of a strict difference cannot be a column.

    To test a homogeneous F of degree n, keep only products of that
    degree. If F(1^n) = 0, each nonzero product must contain a difference,
    since products without one evaluate to 1. Each product has positive
    lex-leading coefficient, with leading exponent tuple the sum of its
    factors' upper shapes. Hence if F has width <= 3, no product can have
    width > 3 (take the largest lex leader). Each strict difference costs
    at least two units of width, so every product has exactly one.
    This proves -Phi(F) >= 0 is necessary on this slice of the semiring.
    """
    if n < 5:
        raise ValueError("the two shapes require n >= 5")

    # For 1/2 < alpha < 1 only box (1,3) is negative at width three.
    # alpha = 3/4 maximizes (1-alpha)*(2*alpha-1), the magnitude of
    # the two extra first-row numerators.
    alpha = Fraction(3, 4)

    def box(i, j):
        offset = (j - 1) * alpha
        return (i - offset) / (n - i + 1 + offset)

    # The common diagram has a column of height n-3 and two extra
    # first-row boxes. The column product telescopes to 1/binom(n,3).
    common = Fraction(1, comb(n, 3)) * box(1, 2) * box(1, 3)
    upper = box(2, 2)
    lower = box(n - 2, 1)
    return -common * (upper - lower)


assert certificate(5) == Fraction(-7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3), mu=(3,1^(n-3),0^2); "
        "exponents denote repetitions. F=P_lambda/P_lambda(1^n)"
        "-P_mu/P_mu(1^n), both at tau. Value is -Phi(F), "
        "where Phi(p_r)=(-1)^(r-1) for 1<=r<=n."
    )
}))
