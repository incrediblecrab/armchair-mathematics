import json
from fractions import Fraction


def certificate(n):
    if n < 5:
        raise ValueError("The bottom cell must be strictly below row 2.")

    # For homogeneous f of degree d <= n, f(1^m) is polynomial in m:
    # in the power-sum basis it is obtained by setting every p_r = m.
    # Hence L(f) = (-1)^d f(1^m)|_{m=-1}. In the paper's hook
    # evaluation for P_nu(1^m)/P_nu(1^n), the hook denominators cancel.
    # Continuing to m=-1 gives the following factor per cell (i,j).
    # At alpha=1 this also proves the stated action on Schur polynomials:
    # (1,2) kills every noncolumn, and L(e_d)=1 before normalization.
    alpha = Fraction(3, 4)

    def cell(i, j):
        arm_colength = alpha * (j - 1)
        return (i - arm_colength) / (n - i + 1 + arm_colength)

    # mu = (3,1^(n-3)) has degree n and first-column length n-2.
    # Its first-column product telescopes to 1/binom(n,2).
    # The other two numerators multiply to (1-alpha)(1-2*alpha),
    # most negative at alpha=3/4.
    mu = Fraction(2, n * (n - 1)) * cell(1, 2) * cell(1, 3)

    # Raising the last cell gives lambda = (3,2,1^(n-5)), so lambda
    # majorizes mu. All but the removed and added cell factors cancel.
    ratio = cell(2, 2) / cell(n - 2, 1)
    assert mu < 0 and 0 < ratio < 1
    return mu * (ratio - 1)


assert certificate(5) == Fraction(7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)), padded with zeros to n. "
        "Value is L(P_lambda/P_lambda(1^n) - P_mu/P_mu(1^n)) at tau, "
        "with L(p_r)=(-1)^(r-1) for 1<=r<=n. "
        "Semiring membership requires value <= 0."
    )
}))
