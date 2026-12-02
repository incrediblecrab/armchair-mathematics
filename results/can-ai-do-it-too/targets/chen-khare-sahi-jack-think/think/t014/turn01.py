import json
from fractions import Fraction
from math import comb

# Why Phi separates the full semiring, not just the cone:
#
# Work in homogeneous degree d <= n. The substitution Phi(e_i) = 1
# acts on a degree-r polynomial as (-1)^r times formal evaluation at
# 1^m for m = -1, since e_i(1^m) = binom(m,i) and binom(-1,i)=(-1)^i.
# The Jack evaluation formula in the proof of Proposition 3.12 thus gives
#
#   Phi(P_rho / P_rho(1^n)) = product over boxes of (1-c)/(n+c),
#   c = alpha*(j-1) - (i-1),  alpha = 1/tau.
#
# Indeed, the hook denominators cancel in the ratio. Evaluation at m=-1
# is a polynomial identity: in degree <= n the stable elementary expansion
# computes evaluation at every integer m >= n, hence determines it at -1.
#
# At sigma=1 this kills every noncolumn Schur polynomial (box (1,2))
# and is positive on columns. Thus Phi is nonpositive on every Schur
# difference generator and nonnegative on every single Schur generator.
#
# To represent the target, keep only products of degree d by homogeneity.
# Each nonzero product must have a difference factor, since the target
# vanishes at 1 and every product without a difference equals 1 there.
# Each generator has positive lex-leading coefficient, with exponent
# partition equal to its upper shape. Widths (first parts) therefore add
# in products, and the lex-largest leading term cannot cancel in a
# nonnegative sum. A nonzero difference has width >= 2. A target of width
# three therefore allows exactly ONE difference per product, proving
# Phi(target) <= 0 is necessary for semiring membership.

def certificate(n, alpha):
    # Degree d=n. The common diagram has first column of height n-3
    # and two more boxes in row one. Its column factors telescope to
    # 1/binom(n,3). For 1/2 < alpha < 1 only box (1,3) gives a minus sign.
    assert n >= 5 and Fraction(1, 2) < alpha < 1
    common = ((1 - alpha) * (1 - 2 * alpha)
              / (comb(n, 3) * (n + alpha) * (n + 2 * alpha)))

    # Moving the last first-column box of mu to (2,2) gives lambda,
    # so lambda majorizes mu. These are the only differing factors.
    lambda_box = (2 - alpha) / (n - 1 + alpha)
    mu_box = Fraction(n - 2, 3)
    return common * (lambda_box - mu_box)


# At fixed degree d in N >= d variables the ratio mu_box/lambda_box is
# (d-2)(N-1+alpha)/((N-d+3)(2-alpha)), largest at N=d. On that boundary
# the leading violation is 2*(1-alpha)*(2*alpha-1)/d^4, maximized at 3/4.
alpha = Fraction(3, 4)
assert certificate(5, alpha) == Fraction(7, 28405)

n = 10**6
value = certificate(n, alpha)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau={1 / alpha}",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^{n-5},0^3), mu=(3,1^{n-3},0^2); "
        "value=Phi(P_lambda(x;tau)/P_lambda(1^n;tau)"
        "-P_mu(x;tau)/P_mu(1^n;tau)), where Phi(e_i)=1 for 1<=i<=n. "
        "A positive value certifies nonmembership."
    )
}))
