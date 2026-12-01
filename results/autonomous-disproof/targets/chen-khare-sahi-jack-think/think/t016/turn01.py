import json
from fractions import Fraction
from math import comb


def chi_normalized_jack(n, heights, tau):
    """Evaluate chi(P_lambda / P_lambda(1^n)); heights is lambda'.

    In degree d <= n, specialization at 1^N is polynomial in N:
    e_k specializes to binom(N,k). At N=-1 this gives (-1)^k, so
    multiplying the specialization by (-1)^d gives chi(e_k)=1.
    The Jack coefficients are stable here: in degree d, (2.8)-(2.10)
    use the same bases and inner product for every N >= d.

    Thus the evaluation product in the proof of Proposition 3.12,
    continued polynomially to N=-1 and divided by its value at N=n,
    gives one factor per cell (i,j):
        (i*tau - (j-1)) / ((n-i+1)*tau + (j-1)).
    The arm-leg denominators cancel. The entire first column contributes
    1/binom(n,heights[0]), so the long column needs no iteration.
    """
    assert sum(heights) <= n
    score = Fraction(1, comb(n, heights[0]))
    for j, height in enumerate(heights[1:], start=2):
        for i in range(1, height + 1):
            score *= (i * tau - (j - 1)) / ((n - i + 1) * tau + (j - 1))
    return score


def certificate(n, tau):
    """Return -chi of the normalized difference.

    Why this tests the semiring, not just the cone:
    Project a proposed representation onto degree n. At 1^n a product
    of plain normalized Schurs is 1, so every surviving nonzero product
    must contain a strict difference. By (2.10) its leading lex monomial
    has the upper shape and positive coefficient. Leading exponents add
    in products; the largest cannot cancel in a nonnegative sum. Thus
    target width 3 rules out two strict differences, each of width >= 2.

    At tau=1 the cell formula gives chi(S_alpha)=0 for a noncolumn
    (cell (1,2)), and a positive value for a column. A strict difference
    has a noncolumn upper shape, hence chi <= 0. All its plain Schur
    factors have chi >= 0. Therefore -chi >= 0 on every eligible product.
    """
    assert n >= 5 and 1 < tau < 2
    mu = chi_normalized_jack(n, (n - 2, 1, 1), tau)
    lam = chi_normalized_jack(n, (n - 3, 2, 1), tau)

    # Moving the lowest box to row 2 changes just two cell factors.
    ratio = 3 * (2 * tau - 1) / ((n - 2) * ((n - 1) * tau + 1))
    assert lam == ratio * mu and mu < lam < 0

    # n^4 * |mu| tends to 2*(1-1/tau)*(2/tau-1), while ratio is
    # O(n^-2). The leading margin is maximal at 1/tau = 3/4.
    return mu - lam


tau = Fraction(4, 3)
assert certificate(5, tau) == Fraction(-7, 28405)
n = 10**6
value = certificate(n, tau)
print(json.dumps({
    "violates": value < 0,
    "parameters": f"n={n}, degree={n}, sigma=1, tau={tau}",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^(n-5)), mu=(3,1^(n-3)), padded with zeros to n "
        "parts. Evaluate -chi on P_lambda/P_lambda(1^n) minus "
        "P_mu/P_mu(1^n), both at tau; chi sends every e_i to 1."
    ),
}))
