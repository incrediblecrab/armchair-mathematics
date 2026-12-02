from fractions import Fraction
import json


def certificate(d):
    """Return L(P_lambda/P_lambda(1) - P_mu/P_mu(1)) with n=d."""
    if d < 5:
        raise ValueError("the box move requires d >= 5")

    # In degree k <= n, evaluation at 1^N sets every p_j to N.
    # Continue this polynomial in N to -1. By homogeneity, multiplying
    # by (-1)^k then gives L, since (-1)^j * (-1) = (-1)^(j-1).
    # In the paper's evaluation formula (proof of Prop. 3.12), the hook
    # denominators cancel on dividing by P(1^n). Thus each box contributes
    # (1-c)/(n+c), where c = alpha*(column-1) - (row-1).
    #
    # At alpha=1 this also proves the Schur test: box (1,2) kills
    # every noncolumn, whereas every factor of a column is positive.
    alpha = Fraction(3, 4)

    def box(c):
        return Fraction(1 - c, d + c)

    # mu has a column of length d-2 and two extra boxes in row one.
    # The column product telescopes to 1/binom(d,2). For the other
    # boxes, (1-alpha)*(1-2*alpha) is most negative at alpha=3/4.
    mu = Fraction(2, d * (d - 1)) * box(alpha) * box(2 * alpha)

    # Move (d-2,1) to (2,2): all other box factors are unchanged.
    lam = mu * box(alpha - 1) / box(3 - d)
    return lam - mu


d = 10**6
value = certificate(d)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={d}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(d-5)), mu=(3,1^(d-3)), padded with zeros to n. "
        "Value is L of the normalized tau-Jack difference lambda minus mu, "
        "where L is multiplicative and L(p_j)=(-1)^(j-1) for 1<=j<=n. "
        "Semiring membership for this width-three difference requires value<=0."
    )
}))
