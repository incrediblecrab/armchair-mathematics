```python
import json
import re
from functools import lru_cache
from math import factorial

import sympy as sp


WITNESS = r'''{
    "N": 2,
    "P(t)": "t^4/4",
    "mu": [2, 2],
    "times": "p_k=Tr(E^k)",
    "normalization": "Z(E)/Z(0)",
    "c_mu_minus_hook_determinant": "-(2*r**2 - 1)*(6*r**2 - 1)/(6*r**2)",
    "r": "integral_R m^2 exp(-2*m^4/4) dm / integral_R exp(-2*m^4/4) dm",
    "strict_bounds_on_r_squared": ["1/6", "1/2"]
}'''


def check(w):
    # The reported discrepancy, moment formula, and bounds are not inputs.
    N, mu = w["N"], tuple(w["mu"])
    if (N != 2 or w["times"] != "p_k=Tr(E^k)"
            or w["normalization"] != "Z(E)/Z(0)"):
        return False, "The witness does not specify the supported normalized two-eigenvalue expansion."
    if not (1 <= len(mu) <= N and all(type(k) is int and k > 0 for k in mu)
            and mu == tuple(sorted(mu, reverse=True))):
        return False, "The witness does not specify a nonempty partition with at most two rows."
    potential = re.fullmatch(r"t\^4/([1-9][0-9]*)", w["P(t)"])
    if potential is None:
        return False, "The potential is not a supported positive quartic monomial."
    slope = sp.Rational(4 * N, int(potential.group(1)))  # N P'(m) = slope*m^3

    r = sp.Symbol("r", positive=True)

    @lru_cache(None)
    def moment(k):
        # Normalized one-variable moments for exp(-N P(m)); define r = M_2.
        if k % 2:
            return sp.S.Zero
        if k == 0:
            return sp.S.One
        if k == 2:
            return r
        # Integrate the derivative of m^(k-3) exp(-N P(m)) over R.
        return (k - 3) * moment(k - 4) / slope

    # Write Phi = t I + v.sigma. Flat measure is proportional to
    # dt |v|^2 d|v| dOmega, so m,n = t +/- |v| have weight (m-n)^2.
    # In the eigenbasis of E, u=(1+cos(theta))/2 is uniform on [0,1].
    # A,B are the diagonal entries of Phi^2; swapping m,n sends u to 1-u,
    # so integrating unordered eigenvalues changes only a cancelling constant.
    m, n, u = sp.symbols("m n u")
    A = u*m**2 + (1-u)*n**2
    B = (1-u)*m**2 + u*n**2

    def integral(poly):
        terms = sp.Poly((m-n)**2 * poly, m, n, u).terms()
        return sum(c * moment(i) * moment(j) / (k + 1)
                   for (i, j, k), c in terms)

    Z0 = integral(1)

    @lru_cache(None)
    def monomial(d, j):
        if j < 0:
            return sp.S.Zero
        # [x^(d-j)y^j] in the integrated exp(-N(xA+yB))/Z0.
        scale = sp.Rational((-N)**d, factorial(d-j) * factorial(j))
        return sp.cancel(scale * integral(A**(d-j) * B**j) / Z0)

    def schur(lam):
        # p_k=x^k+y^k gives H(z)=1/((1-xz)(1-yz)). Jacobi-Trudi then
        # gives s_(d-j,j)=(xy)^j h_(d-2j), with monomial coefficients 1
        # from index j through d-j. First differences recover its coefficient.
        # Schur polynomials with more than two rows vanish at this specialization.
        d = sum(lam)
        j = lam[1] if len(lam) == 2 else 0
        return monomial(d, j) - monomial(d, j-1)

    diagonal = [(row-i-1, sum(k > i for k in mu)-i-1)
                for i, row in enumerate(mu) if row > i]
    hooks = sp.Matrix([[schur((a+1,) + (1,)*b) for _, b in diagonal]
                       for a, _ in diagonal])
    gap = sp.factor(schur(mu) - hooks.det())
    if gap == 0:
        return False, "The integrated Schur coefficient equals its hook determinant."

    # Strict Cauchy-Schwarz for (1,m^2) and (m,m^3): neither pair is
    # proportional on the support R. Thus M2^2 < M4 and M4^2 < M2*M6.
    hi = moment(4)
    lo = sp.cancel(moment(4)**2 / (moment(6) / moment(2)))

    for part in gap.as_numer_denom():
        roots = sp.Poly(part, r, domain=sp.QQ).real_roots()
        if any(z > 0 and lo < z**2 < hi for z in roots):
            return False, "The exact moment bounds do not exclude every zero or pole of the discrepancy."

    return True, (f"The integrated discrepancy for {mu} is {gap}, which cannot "
                  f"vanish since r > 0 and {lo} < r**2 < {hi}.")


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
