import json
from fractions import Fraction as Q
from math import comb


def column_stat(shape, n, alpha):
    """L(P_shape / P_shape(1_n)), with alpha = 1/tau and degree <= n."""
    # The paper's evaluation P_shape(1_N) is polynomial in N (p_r = N).
    # At N = -1, homogeneity gives L(P) = (-1)^degree * P(1_{-1}):
    # scaling by -1 changes p_r = -1 to p_r = (-1)^(r-1).
    # In the normalized hook-content ratio all hook denominators cancel.
    value = Q(1)
    for i, width in enumerate(shape, 1):
        for j in range(width):  # j is column index minus one
            value *= (i - alpha * j) / (n - i + 1 + alpha * j)
    return value


def certificate(n):
    assert n >= 5
    lam = (3, 2) + (1,) * (n - 5)
    mu = (3,) + (1,) * (n - 3)
    assert sum(lam) == sum(mu) == n
    # lam moves the last box of mu's first column up to row 2.
    # Choose alpha to maximize (1-alpha)*(2*alpha-1) on [1/2,1].
    a = Q(3, 4)

    # The first column of mu contributes 1/binom(n,2).
    lower = (1 - a) * (1 - 2*a) / (comb(n, 2) * (n + a) * (n + 2*a))
    # Replace the factor for box (n-2,1) by the one for (2,2).
    ratio = 3 * (2 - a) / ((n - 1 + a) * (n - 2))
    upper = lower * ratio

    assert lower == column_stat(mu, n, a)
    assert upper == column_stat(lam, n, a)
    assert lower < 0 and 0 < ratio < 1
    return upper - lower


assert certificate(5) == Q(7, 28405)
n = 1000
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)), padded with zeros to n. "
        "Value is L(P_lambda/P_lambda(1_n)-P_mu/P_mu(1_n)) at tau, "
        "where L(p_r)=(-1)^(r-1) for 1<=r<=n. "
        "A positive value excludes membership on this width-three, "
        "vanishing-at-ones face of the Schur semiring."
    )
}))
