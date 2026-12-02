import json
from fractions import Fraction
from math import comb


def certificate(k):
    if k < 2:
        raise ValueError("k must be at least 2")
    n = k + 3
    alpha = Fraction(2, 3)  # 1/tau

    # In degree d <= n, (2.8)-(2.10) are stable in the number of
    # variables. Substituting p_j=m therefore gives the hook evaluation
    # in Prop. 3.12 as a polynomial identity in m, including m=-1.
    # By homogeneity, Phi(P) = (-1)^d P[p_j=-1]. Dividing by P(1^n)
    # cancels every hook denominator, leaving this factor per box.
    def box(row, col):
        u = row - alpha * (col - 1)
        return u / (n + 1 - u)

    # At alpha=1 the box (1,2) kills every noncolumn Schur, whereas
    # a column of height h has normalized Phi-value 1/binom(n,h).
    # At the target alpha, the common diagram is (3,1^{k-1}).
    # Its first column contributes prod_{r=1}^k r/(n+1-r).
    common = box(1, 2) * box(1, 3) / comb(n, n - k)
    added = box(2, 2)
    removed = box(k + 1, 1)
    return -common * (added - removed)


assert certificate(2) == Fraction(-1, 4522)
k = 10**6
value = certificate(k)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"k={k}, n=d={k + 3}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^{k-2}), mu=(3,1^k), padded with zeros to n. "
        "Move the last box of mu to row 2 to obtain lambda. "
        "F=P_lambda(x;tau)/P_lambda(1^n;tau)"
        "-P_mu(x;tau)/P_mu(1^n;tau). "
        "Value=-Phi(F), where Phi(p_j)=(-1)^(j-1) for 1<=j<=n."
    )
}))
