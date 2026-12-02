import json
from fractions import Fraction
from math import comb


# Write J_eta = P_eta / P_eta(1^n). In degrees d <= n, Newton's
# identities give H(p_r) = (-1)^(r-1) for H(e_j) = 1 and r <= d.
# Thus H(P_eta) is (-1)^d times P_eta(1^m) evaluated formally at
# m = -1: evaluation at 1^m sends every p_r to m, and negating
# all variables multiplies a homogeneous polynomial by (-1)^d.
# This polynomial continuation uses only stable degrees: for m >= d
# the power-sum inner product and triangularity define the same Jack
# symmetric function. In the paper's hook evaluation (Prop. 3.12),
# the hook denominators cancel between m = -1 and m = n. Consequently
# H(J_eta) is the product over its boxes of the following ratio.
def box_ratio(n, alpha, row, col):
    content = alpha * (col - 1) - (row - 1)
    return (1 - content) / (n + content)


# Why a negative value of -H(F) certifies nonmembership here:
# At sigma = 1, box (1,2) makes H(J_eta) zero for every noncolumn,
# and all factors are positive for a column. A nonzero dominance
# difference has noncolumn upper shape, so its H-value is <= 0.
#
# Retain only products of degree deg(F), since generators are
# homogeneous. Every surviving product must contain a difference:
# F(1^n) = 0, whereas a product without differences evaluates to 1.
# By triangularity, each nonzero generator has positive lex-leading
# coefficient, and a difference has leading first exponent >= 2.
# Leading exponents add in products. The largest leading monomial
# among the products cannot cancel in a nonnegative sum. Hence if
# F has width <= 3, no product can have two differences. With exactly
# one, its H-value is <= 0, as all other factors have H-value >= 0.
def certificate(n):
    if n < 5:
        raise ValueError("the family requires n >= 5")
    alpha = Fraction(3, 4)  # 1/tau; minimizes (1-alpha)*(1-2*alpha)

    # lambda = (3,2,1^(n-5)), mu = (3,1^(n-3)), both of size n.
    # Moving the last box of mu to row 2 gives lambda, so lambda > mu.
    # Their intersection has a column of height n-3 and two extra
    # boxes in row 1. The column product telescopes to 1/binom(n,3).
    common = Fraction(1, comb(n, 3))
    common *= box_ratio(n, alpha, 1, 2) * box_ratio(n, alpha, 1, 3)

    lambda_box = box_ratio(n, alpha, 2, 2)     # 5/(4n-1)
    mu_box = box_ratio(n, alpha, n - 2, 1)    # (n-2)/3
    return -common * (lambda_box - mu_box)


assert certificate(5) == Fraction(-7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)); exponents denote "
        "repetitions, with both partitions padded by zeros to length n. "
        "F=P_lambda(x;tau)/P_lambda(1^n;tau)-P_mu(x;tau)/P_mu(1^n;tau). "
        "The reported value is -H(F), where H(e_j)=1 for 1<=j<=n."
    )
}))
