import json
from fractions import Fraction
from math import comb


def phi_normalized_jack(n, height, extra_cells):
    """Evaluate Phi on P_shape(x; 3/2) / P_shape(1^n; 3/2).

    In degree d <= n, evaluation at 1^N substitutes p_j = N and
    is polynomial in N. On each power-sum monomial of degree d,
    Phi is (-1)^d times this evaluation at N = -1.

    Thus the box evaluation formula in the proof of Proposition 3.12,
    divided by its value at N = n, gives one signed factor per cell:
        (tau*i - (j-1)) / (tau*(n-i+1) + (j-1)).
    At tau = 1 this also proves the claimed Schur specialization:
    cell (1,2) kills every noncolumn, and an unnormalized column maps to 1.
    """
    tau = Fraction(3, 2)
    # The entire first column telescopes to 1 / binom(n, height).
    value = Fraction(1, comb(n, n - height))
    for i, j in extra_cells:
        b = j - 1
        value *= (tau * i - b) / (tau * (n - i + 1) + b)
    return value


def certificate(n):
    if n < 5:
        raise ValueError("the family requires n >= 5")
    top = ((1, 2), (1, 3))
    mu = phi_normalized_jack(n, n - 2, top)
    lam = phi_normalized_jack(n, n - 3, top + ((2, 2),))
    assert mu < 0
    assert lam / mu == Fraction(12, (n - 2) * (3 * n - 1)) < 1
    return lam - mu


assert certificate(5) == Fraction(1, 4522)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "mu=(3,1^(n-3)); lambda=(3,2,1^(n-5)); pad both with zeros to n. "
        "Value is Phi of the normalized Jack difference lambda minus mu, "
        "where Phi(p_j)=(-1)^(j-1) for 1<=j<=n, extended multiplicatively."
    )
}))
