import json
from fractions import Fraction
from math import comb

ALPHA = Fraction(2, 3)  # 1/tau


def cell(n, i, j):
    # In degree k <= n, evaluation at 1_N sets every power sum to N.
    # This is polynomial in N, so it extends to N=-1. By homogeneity,
    # Phi(P) = (-1)^k P(1_{-1}): scaling by -1 sends p_j to (-1)^j p_j.
    # Taking the ratio with P(1_n) in the paper's hook-content evaluation
    # (proof of Prop. 3.12) cancels all hook denominators, cell by cell.
    offset = (j - 1) * ALPHA
    return (i - offset) / (n - i + 1 + offset)


def certificate(n):
    assert n >= 5
    # lambda=(3,2,1^(n-5)) majorizes mu=(3,1^(n-3)):
    # move mu's bottom box (n-2,1) up to (2,2).
    # The common first column contributes prod_{i=1}^{n-3} i/(n-i+1).
    common = Fraction(1, comb(n, 3)) * cell(n, 1, 2) * cell(n, 1, 3)
    added, removed = cell(n, 2, 2), cell(n, n - 2, 1)
    assert common < 0 and 0 < added < removed
    return common * (added - removed)


assert certificate(5) == Fraction(1, 4522)
n = 1000
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        f"lambda=(3,2,1^{n-5}), mu=(3,1^{n-3}), padded with zeros to length {n}. "
        "Value is Phi(P_lambda(x;tau)/P_lambda(1_n;tau) - "
        "P_mu(x;tau)/P_mu(1_n;tau)), with Phi(p_j)=(-1)^(j-1) for 1<=j<=n."
    )
}))
