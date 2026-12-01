```python
import json
import re

import sympy as sp


WITNESS = r'''{
    "L": "Q_2", "p": 2, "q": 2, "n": 2,
    "f": {"coefficient": 1, "monomial_exponents": [1, 2]},
    "alpha_inverse": "1/2", "e_alpha": 1,
    "log_q_abs_alpha_minus_n": "-1",
    "b_f_coefficients_ascending": ["1/2", "2", "5/2", "1"],
    "root_multiplicity": 2
}'''


def valuation(k, p):
    if k == 0:
        raise ValueError("Zero has no finite valuation.")
    v = 0
    while k % p == 0:
        k //= p
        v += 1
    return v


def multiplicity(poly, root):
    if poly.is_zero:
        raise ValueError("The zero polynomial has no finite root multiplicity.")
    m = 0
    while poly.eval(root) == 0:
        poly = poly.diff()
        m += 1
    return m


def check(w):
    field = re.fullmatch(r"Q_(\d+)", w["L"])
    if not field or not sp.isprime(int(field[1])):
        return False, "The specified field is not of the form Q_p for prime p."
    p = q = int(field[1])  # The residue field of Q_p is F_p.
    a = tuple(w["f"]["monomial_exponents"])
    c = w["f"]["coefficient"]
    n = len(a)
    if (w["p"], w["q"], w["n"]) != (p, q, n):
        return False, "The field or dimension data are inconsistent."
    if (type(c) is not int or c == 0 or not any(a)
            or any(type(d) is not int or d < 0 for d in a)):
        return False, "The polynomial is not a nonconstant integer monomial."

    t, s = sp.symbols("t s")
    z = q**n * t

    # Modulo p^m there are (q-1)q^(m-k-1) residues of valuation k<m
    # and one zero residue. Thus min(V,m) gives the exact residue law
    # when Pr(V=k)=(q-1)/q^(k+1), with independent V for each coordinate.
    # For S=v_p(c)+sum(a_i V_i), the zero count is q^(nm) Pr(S>=m).
    H = z**valuation(c, p) * sp.prod((q - 1) / (q - z**d) for d in a)
    # H=E[z^S]; summing z+...+z^S and taking expectation gives F.
    F = sp.cancel(z * (1 - H) / (1 - z))
    pole = sp.Rational(w["alpha_inverse"])
    e = multiplicity(sp.Poly(sp.denom(F), t, domain=sp.QQ), pole)
    if e == 0:
        return False, f"The reduced counting series has no pole at t={pole}."

    mag = abs(1 / pole)
    k = valuation(mag.p, p) - valuation(mag.q, p)
    if sp.Integer(q)**k != mag:
        return False, "The reciprocal pole magnitude does not have the claimed rational base-q logarithm."
    root = k - n

    # Expand an operator in normal order into terms h(s) x^u D^v.
    # Acting on f^(s+1) and dividing by f^s gives exponent a+u-v.
    # Only v=a+u contributes to the constant monomial, and its derivative
    # factors include every a_i(s+1)-j for 0<=j<a_i. Thus their product
    # divides every admissible b(s); D^a attains that product times c.
    factors = (d * (s + 1) - j for d in a for j in range(d))
    b = sp.Poly(c * sp.prod(factors), s, domain=sp.QQ).monic()
    mu = multiplicity(b, root)

    computed = (e, root, b.all_coeffs()[::-1], mu)
    claimed = (w["e_alpha"], sp.Rational(w["log_q_abs_alpha_minus_n"]),
               list(map(sp.Rational, w["b_f_coefficients_ascending"])),
               w["root_multiplicity"])
    if computed != claimed:
        return False, "The reported invariants disagree with the exact reconstruction."

    return not (1 <= mu <= e), (
        f"The pole at t={pole} has order {e}, whereas s={root} has "
        f"multiplicity {mu} in the Bernstein-Sato polynomial."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
