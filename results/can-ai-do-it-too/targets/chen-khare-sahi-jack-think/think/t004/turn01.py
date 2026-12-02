import json
from fractions import Fraction
from math import comb


def certificate(n):
    """
    Set sigma=1 and d=n. The homomorphism Phi(e_k)=1, 1<=k<=n,
    acts on a homogeneous stable polynomial f of degree d<=n as
        Phi(f) = (-1)^d f(1^N)|_{N=-1}.
    Indeed e_k(1^N)=binom(N,k), and (-1)^k binom(-1,k)=1.
    Degree <= n ensures specialization to n variables loses no shapes.

    Write J_rho for P_rho normalized at 1^n. The evaluation product
    in the proof of Prop. 3.12, continued polynomially in N, gives
        Phi(J_rho(tau)) = product over cells (i,j) of
            (i - (j-1)*a) / (n-i+1 + (j-1)*a),   a=1/tau.
    At a=1 this is positive for columns and zero for every other
    shape, by cell (1,2). Thus Phi is nonnegative on normalized
    Schurs and nonpositive on their dominance differences: a column
    is the minimum partition of its degree.

    For a proposed semiring expression, retain its degree-n part by
    homogeneity. At 1^n all products without differences evaluate to
    one, so none can occur for this target. Each nonzero difference
    has a positive lex-leading coefficient and leading width >= 2,
    by triangularity. Leading widths add in products, and the largest
    lex-leading monomial cannot cancel in a nonnegative sum. The
    target has width 3, so every retained product has exactly one
    difference. Its Phi must therefore be <= 0.

    For 1/2 < a < 1, cell (1,3) is the only negative factor at
    width three. Keep it in both shapes. For mu the first column
    contributes 1/binom(n,2); the other two cells give the two
    remaining factors below. To obtain lambda, move cell (n-2,1)
    to (2,2), an upward transfer certifying dominance. This replaces
    a factor of order n by one of order 1/n. The leading magnitude
    of Phi(J_mu) is 2*(1-a)*(2*a-1)/n^4, maximized at a=3/4.
    """
    if n < 5:
        raise ValueError("the two distinct width-three shapes require n >= 5")

    a = Fraction(3, 4)
    phi_mu = ((1 - a) * (1 - 2*a)
              / (comb(n, 2) * (n + a) * (n + 2*a)))
    removed = Fraction(n - 2, 3)
    added = (2 - a) / (n - 1 + a)
    phi_lambda = phi_mu * added / removed
    return phi_lambda - phi_mu


assert certificate(5) == Fraction(7, 28405)
n = 10**6
value = certificate(n)
print(json.dumps({
    "violates": value > 0,
    "parameters": f"n=d={n}, sigma=1, tau=4/3",
    "value": str(value),
    "construction": (
        "lambda=(3,2,1^{n-5},0^3), mu=(3,1^{n-3},0^2); "
        "exponents denote repetitions. Value is Phi(J_lambda-J_mu), "
        "where J is normalized at 1^n and Phi(e_i)=1 for 1<=i<=n. "
        "Semiring membership requires value <= 0."
    )
}))
