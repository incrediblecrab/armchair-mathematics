import json
from fractions import Fraction
from math import comb


def certificate(n):
    """
    Degree d=n, sigma=1, tau=4/3. Phi is the ring map e_j -> 1.

    In degree d <= n, the Jack coefficients are stable: (2.8)-(2.10)
    use the same degree-d bases and inner product in every rank N >= d.
    Evaluating a homogeneous f at 1^N substitutes e_j = binom(N,j).
    At N=-1 this gives e_j=(-1)^j, so Phi(f)=(-1)^d f(1^N)|_{N=-1}.

    The hook evaluation in the proof of Proposition 3.12 therefore gives
      Phi(P_rho / P_rho(1^n)) = product over cells of (1-c)/(n+c),
      c = (j-1)/tau - (i-1), with one-based row i and column j.
    At sigma=1, cell (1,2) kills every noncolumn Schur; all column
    factors are positive. Thus every strict normalized Schur difference
    has nonpositive image (its upper shape cannot be a column).
    """
    if n < 5:
        raise ValueError("the family requires n >= 5")

    # For 1/2 < alpha=1/tau < 1 only the third cell of the common
    # first row is negative. Alpha=3/4 maximizes (1-alpha)(2*alpha-1).
    alpha = Fraction(3, 4)

    def cell(i, j):
        c = alpha * (j - 1) - (i - 1)
        return (1 - c) / (n + c)

    # Common shape (3,1^(n-4)): its first column has length n-3,
    # and its cell factors telescope to 1/binom(n,3).
    shared = cell(1, 2) * cell(1, 3) / comb(n, 3)  # negative, order n^-5

    # Move the lowest box of mu to the highest row that preserves width 3.
    added = cell(2, 2)          # 5/(4n-1)
    removed = cell(n - 2, 1)   # (n-2)/3
    return shared * (added - removed)


assert certificate(5) == Fraction(7, 28405)
n = 1000
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3), mu=(3,1^(n-3),0^2); "
        "value=Phi(P_lambda/P_lambda(1^n)-P_mu/P_mu(1^n)) at tau=4/3, "
        "where Phi(e_j)=1 for 1<=j<=n. Membership requires value<=0."
    )
}))
