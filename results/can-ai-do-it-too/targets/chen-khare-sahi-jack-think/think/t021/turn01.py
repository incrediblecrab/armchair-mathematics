import json
from fractions import Fraction
from math import comb


def certificate(k):
    if k < 2:
        raise ValueError("k must be at least 2")
    n = k + 3
    alpha = Fraction(2, 3)  # 1/tau

    # In degree d <= n, evaluation at 1^N substitutes p_j=N and is
    # polynomial in N. At N=-1, multiplying by (-1)^d gives L.
    # In the paper's box evaluation (proof of Prop. 3.12), dividing
    # by P(1^n) cancels the hook denominators. Each box (i,j) then
    # contributes w(i-alpha*(j-1)), with row and column numbered from 1.
    def w(z):
        z = Fraction(z)
        return z / (n + 1 - z)

    # Common shape (3,1^(k-1)): its first column contributes
    # product_{i=1}^k i/(n+1-i) = 1/binom(n,k) = 1/binom(n,3).
    shared = w(1 - alpha) * w(1 - 2 * alpha) / comb(n, 3)
    added_to_lambda = w(2 - alpha)  # (2,2)
    added_to_mu = w(k + 1)          # (k+1,1)
    return shared * (added_to_lambda - added_to_mu)


assert certificate(2) == Fraction(1, 4522)
k = 10**6
value = certificate(k)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"k={k}, n=d={k+3}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(k-2)), mu=(3,1^k), padded with zeros to n=k+3. "
        "F=P_lambda(x;tau)/P_lambda(1^n;tau)-P_mu(x;tau)/P_mu(1^n;tau). "
        "Value is L(F), substituting p_j=(-1)^(j-1) for 1<=j<=n. "
        "Schur-semiring membership for this width-three difference requires L(F)<=0."
    )
}))
