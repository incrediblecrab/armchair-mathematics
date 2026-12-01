```python
import ast
import json
import operator

import sympy as sp


WITNESS = r'''{"n": 3, "t": "third coordinate of u on the unit sphere", "a": "2/5", "support_functions_on_S": ["1", "1-a*t^2", "1-a*t^2"], "f": "t", "mean": "0", "variance": "1027/1897", "gradient_energy": "870/1897"}'''


def check(data):
    if data["n"] != 3 or data["t"] != "third coordinate of u on the unit sphere":
        raise ValueError("This checker expects zonal data on the unit sphere in R^3.")

    t, s, b, c = sp.symbols("t s b c", real=True)
    names = {"t": t, "a": sp.Rational(data["a"])}
    ops = {ast.Add: operator.add, ast.Sub: operator.sub,
           ast.Mult: operator.mul, ast.Pow: operator.pow}

    def decode(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.BinOp) and type(node.op) in ops:
            return ops[type(node.op)](decode(node.left), decode(node.right))
        raise ValueError("Unsupported expression in witness.")

    def polynomial(text):
        node = ast.parse(text.replace("^", "**"), mode="eval").body
        return sp.Poly(decode(node), t, domain=sp.QQ).as_expr()

    h1, h2, h3 = map(polynomial, data["support_functions_on_S"])
    f = polynomial(data["f"])

    def radii(h):
        azimuthal = h - t * sp.diff(h, t)
        meridional = azimuthal + (1 - t**2) * sp.diff(h, t, 2)
        return azimuthal, meridional

    def interval_min(expr):
        p = sp.Poly(expr, t, domain=sp.QQ)
        points = [-1, 1]
        if p.degree() >= 2:
            points.extend(x for x in p.diff().real_roots() if -1 < x < 1)
        return min(p.eval(x) for x in points)

    for h in (h1, h2, h3):
        # The homogeneous extension |x|h(x3/|x|) has radial Hessian
        # eigenvalue zero and tangential eigenvalues radii(h)/|x|.
        # Nonnegative h ensures convexity across zero and origin containment;
        # positive width in every direction certifies nonempty interior.
        if any(interval_min(p) < 0 for p in (h, *radii(h))):
            return False, "A proposed support fails convexity or origin containment."
        if interval_min(h + h.subs(t, -t)) <= 0:
            return False, "A proposed body has zero width in some direction."

    def nu_over_pi(q):
        # Minkowski addition adds supports. For support H the boundary point
        # H*u + H'*(e3-t*u) has cylindrical radius sqrt(1-t^2)*az and
        # height t*H+(1-t^2)*H', whose derivative is mer. Thus disk slices
        # give volume/pi as the integral of (1-t^2)*az^2*mer.
        #
        # A signed test q is valid here by subtracting the constant M from
        # q+M: for large M both are supports, and the s coefficient is linear in q.
        az, mer = radii(s*q + b*h2 + c*h3)
        mixed = sp.Poly(az**2 * mer, s, b, c).coeff_monomial(s*b*c)
        primitive = sp.Poly((1 - t**2) * mixed, t, domain=sp.QQ).integrate()
        return (primitive.eval(1) - primitive.eval(-1)) / sp.factorial(data["n"] - 1)

    mass = nu_over_pi(h1)
    if mass <= 0:
        return False, "The normalizing mass is not positive."

    def expectation(g):
        return nu_over_pi(h1 * g) / mass

    mean = expectation(f)
    variance = expectation((f - mean)**2)
    # The tangent projection of e3 is e3-t*u, with squared norm 1-t^2.
    energy = expectation((1 - t**2) * sp.diff(f, t)**2)
    refutes = bool(variance > energy)
    relation = "exceeds" if refutes else "does not exceed"
    return refutes, (
        f"With admissible bodies and mean {mean}, the variance {variance} "
        f"{relation} the gradient energy {energy}."
    )


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
