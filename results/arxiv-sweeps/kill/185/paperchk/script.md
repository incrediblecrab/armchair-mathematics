```python
# Nguyen and Yasuda, p. 46 (mathematics transcribed in TeX):
#
# Conjecture 5.22. Let \(w=(w_1,\ldots,w_n)\in\mathbb{N}^n_{\geq 1}\) and
# \(g\in\mathbb{C}[x_1,\ldots,x_n]\) be a \(w\)-weighted homogeneous polynomial
# of \(w\)-degree \(d_0\geq 1\). Suppose that \(g\) defines a hypersurface with
# an isolated singularity in \(\mathbb{A}^n_{\mathbb{C}}\). Then we have
# \[
# \sum_{1\leq i\leq n,e\nmid w_i,e\nmid d_0-w_i}
# \left(\frac{w_i}{e}-\left\lfloor\frac{w_i}{e}\right\rfloor\right)
# \geq
# \sum_{1\leq i\leq n,e\nmid w_i,e\nmid d_0-w_i}
# \left(\frac{d_0}{e}+1-\left\lfloor\frac{d_0}{e}\right\rfloor\right)\frac{w_i}{d_0}
# \]
# for all positive integers \(e\).
#
# Section 5, p. 29:
# "Let \(w=(w_1,\ldots,w_n)\in\mathbb{N}^n_{>0}\). Suppose that
# \(\gcd(w_1,\ldots,w_n)=1\). We set \(|w|=w_1+\ldots+w_n\). A polynomial
# \(g\) in \(n\) variables over a ring is \(w\)-weighted homogeneous if there
# is a natural number \(d\) such that
# \[
# g=\sum_{I=(i_1,\ldots,i_n)\in\mathbb{N}^n,\ \sum_{1\leq j\leq n}i_jw_j=d}
# a_I x_1^{i_1}\ldots x_n^{i_n}.
# \]
# In this case, we say that \(d\) is the \(w\)-degree of \(g\)."
#
# Section 5, p. 30, on the isolated singularity of the homogeneous part:
# "We suppose that \(d_0>1\) and the origin \(O=(0,\ldots,0)\) is the only
# common zero point of \(\frac{\partial f_{d_0w}}{\partial x_1},\ldots,
# \frac{\partial f_{d_0w}}{\partial x_n}\) in \(\mathbb{A}^n_{\mathbb{C}}\).
# Then \(O\) is the isolated singularity of \(D_K(f_{d_0w})\)."
#
# Lemma 3.22, p. 20:
# "where if \(a\) is a real number, then \(\lfloor a\rfloor\) is the largest
# integer less than or equal to \(a\) as usual."

import json
from fractions import Fraction
from math import gcd

from sympy import Poly, QQ, groebner, symbols


PAPER_STATEMENT = r"""Conjecture 5.22. Let \(w=(w_1,\ldots,w_n)\in\mathbb{N}^n_{\geq 1}\) and
\(g\in\mathbb{C}[x_1,\ldots,x_n]\) be a \(w\)-weighted homogeneous polynomial
of \(w\)-degree \(d_0\geq 1\). Suppose that \(g\) defines a hypersurface with
an isolated singularity in \(\mathbb{A}^n_{\mathbb{C}}\). Then we have
\[
\sum_{1\leq i\leq n,e\nmid w_i,e\nmid d_0-w_i}
\left(\frac{w_i}{e}-\left\lfloor\frac{w_i}{e}\right\rfloor\right)
\geq
\sum_{1\leq i\leq n,e\nmid w_i,e\nmid d_0-w_i}
\left(\frac{d_0}{e}+1-\left\lfloor\frac{d_0}{e}\right\rfloor\right)\frac{w_i}{d_0}
\]
for all positive integers \(e\)."""

WITNESS = """{"n": 2, "w": [1, 1], "d0": 2, "g": [
    {"coefficient": 1, "exponents": [2, 0]},
    {"coefficient": 1, "exponents": [0, 2]}], "e": 3}"""


def decide(data):
    n, w, d0, e = (data[key] for key in ("n", "w", "d0", "e"))
    if type(n) is not int or n < 1 or len(w) != n:
        return False, "The weight vector does not have the stated positive dimension."
    if any(type(wi) is not int or wi < 1 for wi in w):
        return False, "The weights are not all positive integers."
    if any(type(k) is not int or k < 1 for k in (d0, e)):
        return False, "The claimed degree and test integer must both be positive integers."

    x = symbols(f"x1:{n + 1}")
    coefficients = {}
    for term in data["g"]:
        powers = tuple(term["exponents"])
        if len(powers) != n or any(type(a) is not int or a < 0 for a in powers):
            return False, "A term does not encode a monomial in the stated polynomial ring."
        coefficients[powers] = coefficients.get(powers, 0) + term["coefficient"]

    g = Poly.from_dict(coefficients, *x, domain=QQ)
    if g.is_zero or any(sum(a * wi for a, wi in zip(m, w)) != d0 for m in g.monoms()):
        return False, "The polynomial is not a nonzero weighted homogeneous polynomial of the claimed degree."

    expr = g.as_expr()
    singular_equations = [expr] + [expr.diff(xi) for xi in x]
    origin = dict.fromkeys(x, 0)
    if any(p.subs(origin) != 0 for p in singular_equations):
        return False, "The origin is not singular, and a nonzero singular point cannot be isolated under weighted scaling."

    # The rational Groebner basis remains a basis over C. A nonzero singular
    # point would have a whole weighted-scaling orbit accumulating at the origin.
    basis = groebner(singular_equations, *x, domain=QQ)
    if not basis.is_zero_dimensional:
        return False, "The singular locus has positive dimension, so the origin is not isolated."

    weights_in_sum = [wi for wi in w if wi % e != 0 and (d0 - wi) % e != 0]
    lhs = sum(Fraction(wi, e) - wi // e for wi in weights_in_sum)
    rhs = (Fraction(d0, e) + 1 - d0 // e) * Fraction(sum(weights_in_sum), d0)
    refutes = lhs < rhs
    generators = ", ".join(map(str, basis.exprs))
    reason = (
        f"The weights have gcd {gcd(*w)}, and {expr} has weighted degree {d0} "
        f"and singular ideal ({generators}), so its only complex singular point is the origin. "
        f"At e = {e} the asserted inequality is {lhs} >= {rhs}, which is "
        f"{'false' if refutes else 'true'}."
    )
    return refutes, reason


if __name__ == "__main__":
    refutes, reason = decide(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "paper_statement": PAPER_STATEMENT, "reason": reason}))
```
