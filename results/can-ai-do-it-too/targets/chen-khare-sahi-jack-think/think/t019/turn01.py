from fractions import Fraction
from math import comb
import json

# Work in degree d <= n, where p_1,...,p_d have no relations.
# For homogeneous f, H(f) = (-1)^d f(1^m)|_{m=-1}, with f(1^m)
# continued polynomially in m. Indeed p_j(1^m)=m, and the degree
# sign changes p_j=-1 to p_j=(-1)^(j-1).
#
# In particular H(s_rho)=0 if rho contains box (1,2), and
# H(e_k)=(-1)^k binom(-1,k)=1. Thus H of a normalized Schur
# difference is <= 0: the upper shape of a nonzero difference
# cannot be a column, since the column is dominance-minimal.
#
# To apply this to the semiring, keep only products of degree n by
# homogeneity. Every nonzero product has positive lex-leading
# coefficient, and its leading exponent is the sum of those of
# its factors, by (2.10). Consequently the largest leading width
# among the products cannot cancel. For a width-three target
# vanishing at 1, each product therefore contains exactly one
# difference, and H of every other factor is nonnegative.

alpha = Fraction(2, 3)  # 1/tau


def box(n, i, j):
    # From the evaluation product in the proof of Prop. 3.12:
    # take (-1)^d P_rho(1^(-1);tau) / P_rho(1^n;tau).
    # All hook denominators cancel, leaving one factor per box.
    offset = alpha * (j - 1)
    return (i - offset) / (n + 1 - i + offset)


def certificate(n):
    if n < 5:
        raise ValueError("the family requires n >= 5")

    # Common shape gamma=(3,1^(n-4)). Its first column contributes
    # product_{i=1}^{n-3} i/(n+1-i) = 1/binom(n,3).
    common = box(n, 1, 2) * box(n, 1, 3) / comb(n, 3)
    upper = box(n, 2, 2)       # lambda adds to the second row
    lower = box(n, n - 2, 1)   # mu adds a new last row
    # common < 0 is of order n^-5; upper/lower is of order n^-2.
    return common * (upper - lower)


assert certificate(5) == Fraction(1, 4522)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau=3/2",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)); pad both with zeros "
        "to length n. Move the last box of mu to row 2 to obtain lambda. "
        "Apply H(p_j)=(-1)^(j-1), 1<=j<=n, to the difference of the "
        "tau-Jacks normalized at 1^n. A positive value separates it "
        "from the sigma-semiring under the width-three bound."
    )
}))
