import json
from fractions import Fraction
from math import comb


def certificate(d):
    if d < 5:
        raise ValueError("The family requires d >= 5.")

    # n = degree = d. In this range the power-sum coefficients of a
    # Jack polynomial are stable: (2.8)-(2.10) are independent of the
    # variable count m for m >= d. Since p_k(1^m) = m, on homogeneous
    # degree r <= d we have L(P) = (-1)^r P(1^m)|_{m=-1}, by polynomial
    # continuation. In the hook evaluation in the proof of Prop. 3.12,
    # dividing by P(1^d) cancels every hook denominator. The resulting
    # normalized L-value is the product of the following cell factors.
    def cell(i, j):
        content = Fraction(2 * (j - 1), 3) - (i - 1)  # tau = 3/2
        return (1 - content) / (d + content)

    # At sigma = 1 the analogous numerator is 1 - (j-i): cell (1,2)
    # kills every noncolumn, and a normalized height-h column gives
    # 1/binom(d,h). At tau = 3/2, width three is the first width with
    # a negative factor, at (1,3). At smaller widths all factors are
    # positive and moving a box upwards decreases its factor.
    #
    # Degree five first permits distinct width-three shapes sharing
    # (1,3). Grow their common first column to height d-3. Its factors
    # multiply to 1/binom(d,3); the two other shared cells are in row 1.
    common = cell(1, 2) * cell(1, 3) / comb(d, 3)

    # Moving the bottom box of mu to row 2 gives lambda, so lambda
    # majorizes mu. The common product is negative of order d^-5.
    # The moved factors are 4/(3d-1) versus (d-2)/3: the two L-values
    # are both negative, but have magnitudes of orders d^-6 and d^-4.
    return common * (cell(2, 2) - cell(d - 2, 1))


assert certificate(5) == Fraction(1, 4522)
d = 10**6
value = certificate(d)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={d}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(d-5)), mu=(3,1^(d-3)), padded with zeros to d "
        "parts; F=P_lambda(x;tau)/P_lambda(1^d;tau) minus the analogous "
        "mu term. Value is L(F), where L(p_k)=(-1)^(k-1) for 1<=k<=d."
    )
}))
