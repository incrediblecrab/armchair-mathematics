```python
import ast
import json
import operator

import sympy as sp


WITNESS = r'''{
  "cocycle": {
    "rule": "Omega_h(tau)=rho([h]) on its cut plane, with [h] the PSL2(Z) class",
    "generators": "S=((0,-1),(1,0)), T=((1,1),(0,1)), R=ST",
    "omega": "(-1+i*sqrt(3))/2",
    "rho_S": [[0, 1], [1, 0]],
    "rho_R": [["omega", "(omega^2-omega)/2"], [0, "omega^2"]]
  },
  "gamma": [[3, -1], [1, 0]],
  "tau_star": "(3+sqrt(5))/2",
  "n": 1,
  "trace": "-1/4"
}'''

OPS = {
    ast.Add: operator.add, ast.Sub: operator.sub, ast.Mult: operator.mul,
    ast.Div: operator.truediv, ast.Pow: operator.pow,
}


def scalar(text, **names):
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.UnaryOp) and isinstance(node.op, ast.USub):
            return -read(node.operand)
        if isinstance(node, ast.BinOp) and type(node.op) in OPS:
            return OPS[type(node.op)](read(node.left), read(node.right))
        if (isinstance(node, ast.Call) and isinstance(node.func, ast.Name)
                and node.func.id == "sqrt" and len(node.args) == 1 and not node.keywords):
            return sp.sqrt(read(node.args[0]))
        raise ValueError(f"Unsupported scalar expression: {text!r}")

    return read(ast.parse(str(text).replace("^", "**"), mode="eval").body)


def matrix(rows, **names):
    return sp.Matrix([[scalar(v, **names) for v in row] for row in rows])


def image(h, rho_s, rho_r):
    s = sp.Matrix([[0, -1], [1, 0]])
    t = sp.Matrix([[1, 1], [0, 1]])
    rho_t = (rho_s * rho_r).applyfunc(sp.simplify)  # T = S^{-1}R, rho_S^{-1} = rho_S.
    prefix = sp.eye(rho_s.rows)

    while h[1, 0] != 0:
        q = h[0, 0] // h[1, 0]
        # Strip T^q S on the left; the new lower-left entry is a signed remainder.
        h = s.inv() * t**(-q) * h
        prefix = (prefix * rho_t**q * rho_s).applyfunc(sp.simplify)

    # Now h = d T^(b*d), where d = +/-1 is projectively trivial.
    return prefix * rho_t**(h[0, 1] * h[1, 1])


def check(w):
    c = w["cocycle"]
    if (c["rule"] != "Omega_h(tau)=rho([h]) on its cut plane, with [h] the PSL2(Z) class"
            or c["generators"] != "S=((0,-1),(1,0)), T=((1,1),(0,1)), R=ST"):
        return False, "The witness does not specify the supported constant PSL2(Z) rule."

    omega = scalar(c["omega"], i=sp.I)
    a = matrix(c["rho_S"], omega=omega)
    b = matrix(c["rho_R"], omega=omega)
    if a.rows == 0 or a.rows != a.cols or a.shape != b.shape:
        return False, "The generator images are not square matrices of the same positive size."

    # PSL2(Z) = <S,R | S^2 = R^3 = 1>. These relations also imply invertibility;
    # the representation law is the cocycle law since the matrices are constant and holomorphic.
    identity = sp.eye(a.rows)
    if (a**2).applyfunc(sp.simplify) != identity or (b**3).applyfunc(sp.simplify) != identity:
        return False, "The generator images violate a defining relation of PSL2(Z)."

    g = matrix(w["gamma"])
    if g.shape != (2, 2) or not all(v.is_Integer for v in g) or g.det() != 1:
        return False, "The supplied gamma is not in SL2(Z)."
    t = g.trace()
    if t <= 2:
        return False, "The trace of gamma is not greater than two."
    n = w["n"]
    if type(n) is not int or n == 0:
        return False, "The supplied power is not a nonzero integer."

    tau = scalar(w["tau_star"])
    if tau.is_real is not True:
        return False, "The supplied fixed point is not certified real."
    epsilon = (t + sp.sqrt(t*t - 4)) / 2
    gn = g**n
    for h, m in ((g, 1), (gn, n)):
        ha, hb, hc, hd = h
        den = hc*tau + hd
        if sp.simplify(den*tau - ha*tau - hb) != 0:
            return False, "The supplied point fails the fixed-point equation."
        # Since epsilon > 1, either exact equality certifies a positive cut-plane denominator.
        if all(sp.simplify(den - epsilon**j) != 0 for j in (m, -m)):
            return False, "The fixed-point denominator is not a positive eigenvalue of the matrix."

    # Ignore the reported trace: integrality depends on the trace of the reconstructed image.
    tr = sp.simplify(image(gn, a, b).trace())
    x = sp.Symbol("x")
    p = sp.Poly(sp.minimal_polynomial(tr, x), x, domain=sp.QQ).monic()
    if any(coeff.q != 1 for coeff in p.all_coeffs()):
        return True, (f"For n={n} the trace {tr} has monic minimal polynomial {p.as_expr()} "
                      "with a noninteger coefficient, ruling out algebraic integrality in any field.")
    return False, f"The recomputed trace {tr} does not give an obstruction to algebraic integrality."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
