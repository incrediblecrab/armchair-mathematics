from fractions import Fraction
from itertools import accumulate
from math import comb, prod
import json


def phi_jack(columns, n):
    """Phi(P_lambda(x;4/3) / P_lambda(1_n;4/3)), by column heights."""
    assert sum(columns) <= n

    # In degrees <= n, e_i -> 1 gives p_r -> (-1)^(r-1).
    # On a homogeneous polynomial of degree d this is (-1)^d times
    # p_r -> -1. The latter is the polynomial continuation to m=-1
    # of evaluation at 1_m (where every p_r equals m).
    # In the paper's hook evaluation, the hook denominators thus cancel
    # against those at m=n. With alpha=3/4 and zero-based column j,
    # the signed ratio per box is (4*i - 3*j)/(4*(n-i+1) + 3*j).
    value = Fraction(1)
    for j, height in enumerate(columns):
        rows = range(1, height + 1)
        value *= Fraction(
            prod(4*i - 3*j for i in rows),
            prod(4*(n-i+1) + 3*j for i in rows),
        )
    return value


def certificate(k):
    assert k >= 1
    d = 3*k + 2
    lam = (k + 1, k + 1, k)  # Column heights, not row lengths.
    mu = (d - 2, 1, 1)
    assert sum(lam) == sum(mu) == d
    assert all(a <= b for a, b in zip(accumulate(lam), accumulate(mu)))
    # Conjugation reverses dominance, so lambda majorizes mu.

    left, right = phi_jack(lam, d), phi_jack(mu, d)
    # The long first column contributes 1/binom(d,2). The remaining
    # two boxes give the factors responsible for the negative sign.
    assert right == Fraction(-1, comb(d, 2) * (4*d + 3) * (2*d + 3))
    assert right < left < 0
    return left - right


assert certificate(1) == Fraction(7, 28405)
k = 100
n = 3*k + 2
value = certificate(k)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"k={k}, n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda has k rows of length 3 followed by one row of length 2; "
        "mu has one row of length 3 followed by d-3 rows of length 1. "
        "Pad both with zeros to length n. The value is Phi of the "
        "normalized Jack difference lambda minus mu, with Phi(e_i)=1 "
        "for 1<=i<=n. A positive value violates the necessary bound."
    ),
}))
