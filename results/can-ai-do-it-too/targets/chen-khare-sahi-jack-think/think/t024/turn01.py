from fractions import Fraction
from math import comb
import json


def certificate(n):
    """
    Let J(v) be the Jack polynomial normalized at 1^n. For degree d <= n,
    the substitution phi(p_j) = (-1)^(j-1) amounts, by homogeneity, to
    (-1)^d times principal specialization at a formal number m = -1 of
    ones: principal specialization sends each p_j to m. The hook-content
    evaluation in the proof of Proposition 3.12 therefore gives

      phi(J(v)) = product over boxes (i,j) of
                  (i - alpha*(j-1)) / (n-i+1 + alpha*(j-1)),

    with one-based indices and alpha = 1/tau. The hook denominators
    cancel in the normalization. Evaluation at m = -1 is polynomial
    evaluation, not evaluation on a vector with negative length.

    For sigma = 1 the box (1,2) kills every noncolumn, while columns
    have positive specialization. Hence each nonzero Schur difference
    has phi <= 0: its upper partition cannot be a column.

    To apply this to the full semiring, keep the homogeneous degree-n
    component. At 1^n, pure products evaluate to 1, so none can occur
    in a nonnegative representation of our difference. In lex order
    every nonzero generator has positive leading coefficient by (2.10).
    Leading widths add in products, and the largest leading monomial
    cannot cancel in a nonnegative sum. The target has width 3, so each
    product has at most one difference, since each difference has
    leading width >= 2. All its other factors have phi >= 0. Therefore
    -phi(target) < 0 certifies nonmembership, not just cone failure.
    """
    if n < 5:
        raise ValueError("The construction requires n >= 5.")
    alpha = Fraction(3, 4)

    # mu has a column of height n-2 and two extra boxes in row one.
    # The column factors telescope to 1 / binom(n, n-2).
    phi_mu = (Fraction(1, comb(n, 2))
              * (1 - alpha) / (n + alpha)
              * (1 - 2 * alpha) / (n + 2 * alpha))

    # Raising the box (n-2, 1) to (2, 2) gives lambda and proves dominance.
    # Only these two box factors enter the ratio.
    removed = Fraction(n - 2, 3)
    added = (2 - alpha) / (n - 1 + alpha)
    phi_lam = phi_mu * added / removed
    return phi_mu - phi_lam  # -phi(J(lambda) - J(mu))


assert certificate(5) == Fraction(-7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)); pad both with zeros "
        "to length n. Normalize each Jack at 1^n. The separator is "
        "-phi on their difference, where phi(p_j)=(-1)^(j-1) for 1<=j<=n."
    )
}))
