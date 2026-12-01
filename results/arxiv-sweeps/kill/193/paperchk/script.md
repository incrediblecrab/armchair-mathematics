```python
# Kien Huu Nguyen, arXiv:2610.01748v1, Introduction, p. 3
# (typeset formulas linearized; paragraph line breaks unwrapped):
#
# “Moreover, one also expects that a/b − n is a root of multiplicity at most
# e_α of b_f(s).”
#
# Hypotheses, definitions and conventions:
#
# §1: “Let X be a scheme of finite type over ℤ.”
#
# §2.1: “Let K be a number field and O_K be its ring of integers. Throughout
# this paper, a local field L over O_K is a finite extension of ℚ_p or
# 𝔽_p((t)) which is endowed with a ring homomorphism φ : O_K → L. Let L be a
# local field over O_K, we denote by O_L the ring of integers in L and M_L
# the maximal ideal of O_L.”
# “We denote by k_L = O_L/M_L the residue field of L, p_L be the
# characteristic of k_L and q_L the cardinality of k_L.”
#
# §2.2: “In this paper, a hypersurface in 𝔸^n_R (resp. ℙ^n_R) is the closed
# subscheme of 𝔸^n_R (resp. ℙ^n_R) defined by a non-constant polynomial
# (resp. homogeneous polynomial) f ∈ R[x_1, ..., x_n].”
#
# §1, (1.6): “we consider the Igusa local zeta function of X associated to
# each non-Archimedean local field L:
# Z_{L,X}(t) := ∑_{m≥1} #X(O_L/M_L^m)t^m.”
#
# §1, (1.7): “Now, we suppose that L is a non-Archimedean local field of
# characteristic zero. Let us write
# Z_{L,X}(t) = G_{L,X}(t) + ∑_{α∈A_{L,X}} H_{L,α}(t)/(1 − αt)^{e_α}
# for a finite set A_{L,X} ⊂ ℂ, a polynomial G_{L,X}(t) ∈ ℂ[t] together
# with a positive integer e_α and a non-zero polynomial H_{L,α}(t) ∈ ℂ[t]
# of degree at most e_α − 1 for each α ∈ A_{L,X}.”
# “Let us fix α ∈ A_{L,X}. Then one can show that there are positive
# integers a, b such that α^b = q_L^a.”
# “More profoundly, if X is defined by a non-constant polynomial
# f ∈ ℤ[x_1, ..., x_n] then the monodromy conjecture of Igusa predicts that
# exp(2πia/b) is an eigenvalue of the monodromy action on some cohomology
# group of the Milnor fiber of f around some point x^(0) ∈ X(ℂ) (see
# [33, 21]).”
# “A stronger version of the monodromy conjecture (the strong monodromy
# conjecture) is stated that a/b − n is a root of the Bernstein-Sato
# polynomial b_f(s) of f (see [33, 21]). Where, b_f(s) is the monic
# polynomial b(s) of smallest degree such that there is
# P ∈ ℚ[x_1, ..., x_n, ∂f/∂x_1, ..., ∂f/∂x_n, s] such that
# P f^(s+1) = b_f(s) f^s (see [3]).”
#
# §5.2: “Let J_f = (∂f/∂x_1, ..., ∂f/∂x_n) ⊂ K[x_1, ..., x_n] be the
# Jacobian ideal of f.”

import json
from math import isqrt

import sympy as sp


STATEMENT = (
    "Moreover, one also expects that a/b − n is a root of multiplicity "
    "at most e_α of b_f(s)."
)

WITNESS = r"""
{"L": "Q_2", "p": 2, "q": 2, "n": 2,
 "f": {"coefficient": 1, "monomial_exponents": [1, 2]},
 "alpha_inverse": "1/2", "e_alpha": 1, "log_q_abs_alpha_minus_n": "-1",
 "b_f_coefficients_ascending": ["1/2", "2", "5/2", "1"],
 "root_multiplicity": 2}
"""


def order_at(poly, point):
    if poly.is_zero:
        raise ValueError("The zero polynomial has no finite vanishing order.")
    order = 0
    while poly.eval(point) == 0:
        order += 1
        poly = poly.diff()
    return order


def counting_series(p, exponents, coefficient, t):
    v, unit = 0, abs(coefficient)
    while unit % p == 0:
        v += 1
        unit //= p

    # Mod p^m, a coordinate has valuation k<m with fraction (p-1)/p^(k+1);
    # the remaining fraction p^(-m) is the zero residue. Thus independent
    # geometric valuations give the exact fraction with V=ord_p(f) >= m.
    # If F(u)=E[u^V], summing u+...+u^V gives the tail series. Substituting
    # u=p^n*t converts each fraction to the unnormalized count in (1.6).
    u = p ** len(exponents) * t
    F = u**v
    for d in exponents:
        F *= sp.Integer(p - 1) / (p - u**d)
    return sp.cancel(u * (1 - F) / (1 - u))


def usual_differential_b(exponents, s):
    # For contrast, in the Weyl algebra, x^i ∂^j applied to f^(s+1)
    # contributes to the coefficient of f^s only if j=d+i componentwise.
    # Its falling factorials then contain every factor below. Taking j=d,
    # i=0 attains the product up to a nonzero scalar, proving minimality.
    factors = (d * (s + 1) - j for d in exponents for j in range(d))
    return sp.Poly(sp.prod(factors), s, domain=sp.QQ).monic()


def printed_b(f, xs, s):
    # The printed generators are ∂f/∂x_i, not ∂/∂x_i. They already belong
    # to Q[x], so P acts by multiplication. Cancelling f^s requires Pf=b(s).
    # Thus the admissible b form (f) ∩ Q[s]. Lex elimination gives its monic
    # generator if nonzero; the zero ideal contains no monic polynomial.
    basis = sp.groebner([f], *xs, s, order="lex", domain=sp.QQ)
    return next(
        (sp.Poly(g, s, domain=sp.QQ).monic()
         for g in basis if g.free_symbols.isdisjoint(xs)),
        None,
    )


def decide(w):
    p, q, n = w["p"], w["q"], w["n"]
    if (type(p) is not int or p < 2
            or any(p % d == 0 for d in range(2, isqrt(p) + 1))
            or w["L"] != f"Q_{p}" or q != p):
        return False, "The field and residue data do not specify the claimed ℚ_p."

    c, ds = w["f"]["coefficient"], w["f"]["monomial_exponents"]
    if (type(c) is not int or c == 0 or len(ds) != n
            or any(type(d) is not int or d < 0 for d in ds) or not any(ds)):
        return False, "The data do not define a nonconstant integral monomial in n variables."

    xs = sp.symbols(f"x:{n}")
    s, t = sp.symbols("s t")
    f = c * sp.prod(x**d for x, d in zip(xs, ds))
    num, den = counting_series(p, ds, c, t).as_numer_denom()
    t0 = sp.Rational(w["alpha_inverse"])
    e = (order_at(sp.Poly(den, t, domain=sp.QQ), t0)
         - order_at(sp.Poly(num, t, domain=sp.QQ), t0))
    if t0 == 0 or e <= 0 or e != w["e_alpha"]:
        return False, "The claimed reciprocal pole and order do not agree with (1.6)."

    shift = sp.Rational(w["log_q_abs_alpha_minus_n"])
    a, b = (shift + n).as_numer_denom()
    if a <= 0 or b <= 0 or (1 / t0)**b != q**a:
        return False, "The claimed exponent fails the exact identity α^b = q_L^a."

    claimed = sp.Poly.from_list(
        [sp.Rational(v) for v in reversed(w["b_f_coefficients_ascending"])],
        s, domain=sp.QQ,
    )
    actual = printed_b(f, xs, s)
    if actual is None:
        reason = (
            "The printed generators ∂f/∂x_i are polynomials, so Pf=b(s) "
            "forces b(s)=0 at the origin and excludes every monic b(s)."
        )
        usual = usual_differential_b(ds, s)
        k = order_at(usual, shift)
        if usual == claimed and k == w["root_multiplicity"] and k > e:
            reason += (
                f" The pole at t={t0} has order {e}, but the root of order {k} "
                f"at s={shift} belongs to the usual differential-operator polynomial."
            )
        return False, reason

    k = order_at(actual, shift)
    if actual != claimed or k != w["root_multiplicity"]:
        return False, "The proposed polynomial or root multiplicity fails the printed definition."
    return not (1 <= k <= e), f"The pole order is {e} and the root multiplicity is {k}."


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": STATEMENT, "reason": reason}))
```
