```python
import json
from itertools import combinations

import sympy as sp


WITNESS = r'''{
  "k": "Q", "n": 5, "I": [1], "j": 0,
  "f_terms_coeff_exponents": [
    [1, [3, 0, 0, 0, 0]], [1, [0, 3, 0, 0, 0]],
    [1, [0, 0, 3, 0, 0]], [1, [0, 0, 0, 3, 0]],
    [1, [0, 0, 0, 0, 3]]
  ],
  "point_on_center": [0, 1, -1, 0, 0], "r": 3,
  "E": "t=0 in x1=t, f=t^r*u, x3,...,xn unchanged, over the center component through the indicated point",
  "d": 3, "s": 0, "A_E": 4, "ord_E_J": 6, "ord_E_D": 0,
  "sigma_upper": "4/3", "target": "5/3"
}'''


class NotCertified(Exception):
    pass


def check(w):
    n, j, r = w["n"], w["j"], w["r"]
    I = tuple(i - 1 for i in w["I"])
    p = w["point_on_center"]
    if w["k"] != "Q" or w["E"] != (
        "t=0 in x1=t, f=t^r*u, x3,...,xn unchanged, "
        "over the center component through the indicated point"
    ):
        raise NotCertified("The field or divisor differs from the chart implemented here.")
    if n < 2 or len(p) != n or not isinstance(r, int) or r < 1:
        raise NotCertified("The chart parameters are invalid.")
    if (not I or len(set(I)) != len(I) or not set(I) <= set(range(n))
            or not 0 <= j <= len(I)):
        raise NotCertified("The index set or minor order is invalid.")

    x = sp.symbols(f"x1:{n + 1}")

    def monomial(e):
        if len(e) != n or any(a < 0 for a in e):
            raise NotCertified("A polynomial exponent vector is invalid.")
        return sp.prod(v**a for v, a in zip(x, e))

    P = sp.Poly(sum(sp.Rational(c) * monomial(e)
                    for c, e in w["f_terms_coeff_exponents"]), *x, domain=sp.QQ)
    f, d = P.as_expr(), P.total_degree()
    if d < 3:
        raise NotCertified("The polynomial has degree below three.")
    top = sum(c * monomial(e) for e, c in P.terms() if sum(e) == d)

    # The initial ideal has the same dimension, also over Qbar. Its zero
    # locus is the union of coordinate planes on which every generator vanishes.
    G = sp.groebner([top.diff(v) for v in x], *x, order="grevlex", domain=sp.QQ)
    supports = [{i for i, a in enumerate(g.LM(order=G.order).exponents) if a}
                for g in G.polys]
    s = max(h for h in range(n + 1) for free in combinations(range(n), h)
            if not any(support.issubset(free) for support in supports))

    t, u = sp.symbols("t u")
    F = f.subs(x[0], t) - t**r * u
    q = dict(zip((t, *x[1:], u), (*p, 1)))
    if p[0] != 0 or F.subs(q) != 0 or F.diff(x[1]).subs(q) == 0:
        raise NotCertified("The indicated point does not certify the required smooth chart.")

    # This graph is birational: off t=0 its inverse sets u=f/x1**r.
    # It is the x1**r-chart of the blowup of (x1**r,f). Since F_x2(q)
    # is a unit, (t,u,x3,...,xn) are local etale coordinates, and t=0
    # defines a single smooth prime divisor locally through q.
    graph = sp.groebner([F], x[1], t, u, *x[2:], order="lex", domain=sp.QQ)

    def order(g):
        rem = graph.reduce(g.subs(x[0], t))[1]
        if rem == 0:
            return sp.oo
        (v,), coeff = sp.Poly(rem, t).terms()[-1]
        # The remainder exhibits divisibility by t**v on the chart.
        # A nonzero residual value at q proves exactness along its divisor.
        if coeff.subs(q) == 0:
            raise NotCertified("The leading coefficient does not certify the order at this point.")
        return v

    # Only the x2 row differs from the identity in the map to affine
    # space, so its Jacobian determinant is dx2/du = -F_u/F_x2.
    A = 1 + order(-F.diff(u)) - order(F.diff(x[1]))
    J = [f**2] + [f.diff(x[i])**3 for i in I]
    D = ([sp.Integer(1)] if j == 0 else
         [sp.hessian(f, [x[i] for i in S]).det() for S in combinations(I, j)])
    vJ, vD = min(map(order, J)), min(map(order, D))
    if vJ == sp.oo or vJ <= 0 or vD == sp.oo:
        raise NotCertified("This divisor and minor order give no finite threshold bound.")

    # A common log resolution dominating the blowup can retain this divisor;
    # one divisor and one minor order suffice for an upper bound on sigma_I.
    upper = sp.Rational(2 * A + vD, vJ) - sp.Rational(j, 6)
    target = min(sp.Rational(n - s, d),
                 sp.Rational(2 * (n - s) + d - 3, 3 * (d - 1)))
    if upper < target:
        return True, (f"With d={d} and s={s}, the divisor has A={A}, ord(J)={vJ}, "
                      f"and ord(D)={vD}, giving sigma_I <= {upper} < {target}.")
    return False, f"The certified upper bound {upper} is not below the target {target}."


if __name__ == "__main__":
    try:
        refutes, reason = check(json.loads(WITNESS))
    except NotCertified as exc:
        refutes, reason = False, str(exc)
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
