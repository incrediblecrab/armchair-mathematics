from fractions import Fraction
from math import comb
import json


def certificate(n):
    """
    Let L be the homomorphism p_j -> (-1)^(j-1), 1 <= j <= n.
    In degree d <= n the Jack power-sum expansion is stable: the basis
    change and inner product in (2.8)-(2.10) are independent of the
    number N of variables for N >= d. Thus P[p_j=N] is a polynomial
    in N given by the evaluation formula in the proof of Prop. 3.12.
    Evaluate it at N=-1 and multiply by (-1)^d by homogeneity. After
    division by P(1^n), the hooks cancel and the result is

        L(P_rho / P_rho(1^n))
          = product over cells (i,j) of
            (i - (j-1)/tau) / (n+1-i + (j-1)/tau).

    At sigma=1 the cell (1,2) kills every noncolumn; columns give
    positive values. To test semiring membership, keep only products
    of the target degree (all generators are homogeneous), omitting
    zero terms. Since F(1^n)=0, every remaining product must contain
    a difference. Its lex-leading exponent is the sum of those of
    its factors, with positive leading coefficient by (2.10).
    Hence the largest first exponent among products survives in F.
    Each nonzero difference has leading width >= 2, since a column
    cannot strictly majorize another partition. At width <= 3 there
    is therefore exactly one difference per product. Its dominant
    Schur term is killed by L, and all undifferenced factors have
    nonnegative L. Consequently L(F) > 0 certifies nonmembership.
    """
    if n < 5:
        raise ValueError("The construction requires n >= 5")

    # lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)), both of degree n.
    # Moving the last cell of mu's first column to (2,2) gives lambda.
    u = Fraction(2, 3)  # 1/tau
    shared = (1 - u) * (1 - 2*u) / ((n + u) * (n + 2*u))

    # A first column of height h contributes 1/binom(n,h).
    # The shared off-column cells are (1,2) and (1,3).
    lower = shared / comb(n, 2)
    upper = shared * (2 - u) / ((n - 1 + u) * comb(n, 3))
    return upper - lower


assert certificate(5) == Fraction(1, 4522)
n = 1_000_000
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)), padded with zeros to n. "
        "F=P_lambda(x;tau)/P_lambda(1^n;tau)-P_mu(x;tau)/P_mu(1^n;tau). "
        "Value is L(F), with L(p_j)=(-1)^(j-1) for 1<=j<=n."
    )
}))
