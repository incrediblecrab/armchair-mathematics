import json
from fractions import Fraction
from itertools import accumulate
from math import comb


def column_stat(columns, n):
    """
    Phi sends p_r to (-1)^(r-1). On a homogeneous polynomial of degree
    d <= n this is (-1)^d times evaluation at 1^N continued to N=-1:
    both substitutions agree on every power-sum monomial of degree d.

    At the Schur parameter, the evaluation formula in Proposition 3.12
    therefore gives Phi(s_column)=1 and Phi(s_noncolumn)=0 (box (1,2)
    gives zero). Hence Phi extracts the unnormalized column coefficient.

    For a normalized Jack, the hook denominators in that same formula
    cancel. At alpha=1/tau=3/4, box (i,j+1) contributes the ratio below.
    """
    num = den = 1
    for j, height in enumerate(columns):
        for i in range(1, height + 1):
            num *= 4 * i - 3 * j
            den *= 4 * (n - i + 1) + 3 * j
    return Fraction(num, den)


def certificate(k):
    n = 3 * k + 2
    lam = (k + 1, k + 1, k)  # column heights of (3^k, 2)
    mu = (n - 2, 1, 1)       # column heights of (3, 1^(n-3))
    assert sum(lam) == sum(mu) == n
    # Conjugation reverses dominance.
    assert all(a <= b for a, b in zip(accumulate(lam), accumulate(mu)))

    upper = column_stat(lam, n)
    lower = column_stat(mu, n)
    # The long first column telescopes to 1/binom(n,2).
    assert lower == Fraction(-1, comb(n, 2) * (4 * n + 3) * (2 * n + 3))
    # Each column of height h contributes at most 1/binom(n,h) in magnitude.
    assert abs(upper) <= Fraction(1, comb(n, k + 1)**2 * comb(n, k))
    return upper - lower


assert certificate(1) == Fraction(7, 28405)
k = 128
d = 3 * k + 2
value = certificate(k)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"k={k}, n=d={d}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3 repeated k times,2); mu=(3,1 repeated d-3 times); "
        "pad both with zeros to length n. Value is the coefficient of "
        "s_(1^d) in P_lambda(x;tau)/P_lambda(1^n;tau) minus "
        "P_mu(x;tau)/P_mu(1^n;tau); a positive value separates this "
        "width-three difference from the Schur semiring."
    ),
}))
