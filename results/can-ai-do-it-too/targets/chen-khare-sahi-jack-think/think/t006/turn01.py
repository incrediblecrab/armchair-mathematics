import json
from fractions import Fraction
from math import comb


def certificate(n):
    if n < 5:
        raise ValueError("This family requires n >= 5")
    tau = Fraction(3, 2)

    # In degree d <= n the power-sum expansion is stable. Assigning every
    # p_r = z gives evaluation at 1^z for integers z >= d, hence the hook
    # evaluation in the proof of Prop. 3.12 extends polynomially to z = -1.
    # By homogeneity, L(F) is (-1)^d times that evaluation. For J = P/P(1^n)
    # the hooks cancel, leaving this signed factor per cell (indices from 1).
    def cell(i, j):
        return (i * tau - (j - 1)) / ((n - i + 1) * tau + (j - 1))

    # mu = (3, 1^(n-3)). Its first column has height n-2, so the product
    # of its factors i/(n-i+1) is 1/binom(n,2).
    L_mu = Fraction(1, comb(n, 2)) * cell(1, 2) * cell(1, 3)

    # Moving (n-2,1) to (2,2) gives lambda, which majorizes mu.
    # The ratio is 12/((n-2)(3n-1)), strictly between 0 and 1.
    L_lam = L_mu * cell(2, 2) / cell(n - 2, 1)
    return L_mu - L_lam  # -L(J_lambda - J_mu)


n = 10**6
assert certificate(5) == Fraction(-1, 4522)
value = certificate(n)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n=d={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5),0^3); mu=(3,1^(n-3),0^2); "
        "J=P(x;tau)/P(1^n;tau); D=J_lambda-J_mu; value=-L(D), "
        "where L(p_r)=(-1)^(r-1) for 1<=r<=n, extended multiplicatively."
    )
}))
