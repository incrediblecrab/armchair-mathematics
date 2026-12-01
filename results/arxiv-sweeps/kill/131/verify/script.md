```python
import ast
import json
import re

import sympy as sp


WITNESS = r'''{"d": 2, "pi": ["1/3", "2/3"], "window_starts": "(1+i*k,1+j*k), 0<=i,j<floor(n/k)", "lower_bound_on_H(D)/n^2": "epsilon*H(pi)/(4*(1+epsilon))"}'''


class Uncertified(ValueError):
    pass


def expression(text, names, allow_division=False):
    """Read exact arithmetic without evaluating Python from the witness."""
    def read(node):
        if isinstance(node, ast.Constant) and type(node.value) is int:
            return sp.Integer(node.value)
        if isinstance(node, ast.Name) and node.id in names:
            return names[node.id]
        if isinstance(node, ast.BinOp):
            a, b = read(node.left), read(node.right)
            if isinstance(node.op, ast.Add):
                return a + b
            if isinstance(node.op, ast.Mult):
                return a * b
            if isinstance(node.op, ast.Div) and allow_division and b.is_positive is True:
                return a / b
        raise Uncertified("The witness contains an unsupported arithmetic expression.")

    try:
        return read(ast.parse(text, mode="eval").body)
    except SyntaxError as exc:
        raise Uncertified("The witness contains malformed arithmetic.") from exc


def check(w):
    d = w["d"]
    pi = tuple(map(sp.Rational, w["pi"]))
    if type(d) is not int or d < 2:
        raise Uncertified("The dimension is not admissible.")
    if sum(pi) != 1 or len(set(pi)) < 2 or not all(0 < p < 1 for p in pi):
        raise Uncertified("The probabilities do not form a positive non-uniform law.")
    h = -sum(p * sp.log(p) for p in pi)  # Exact and positive since 0 < p < 1.

    layout = re.fullmatch(r"\(([^,]+),([^,]+)\),0<=i,j<floor\(n/k\)",
                          "".join(w["window_starts"].split()))
    if layout is None or len(layout.groups()) != d:
        raise Uncertified("The window layout does not specify the required axes.")

    # This parametrizes EVERY 1 <= k <= n: divide n by k, then set
    # u = floor(n/k)-1, r = n mod k, and s = k-1-r.
    u, r, s = sp.symbols("u r s", integer=True, nonnegative=True)
    q, k = u + 1, r + s + 1
    n = q * k + r

    def nonnegative(poly):
        # Nonnegative rational coefficients certify the sign on the whole orthant.
        return all(c >= 0 for c in sp.Poly(poly, u, r, s, domain=sp.QQ).coeffs())

    t = sp.Symbol("t", integer=True, nonnegative=True)
    for axis, name in zip(layout.groups(), ("i", "j")):
        start = expression(axis, {name: t, "k": k})
        first = start.subs(t, 0)
        step = start.subs(t, 1) - first
        last_cell = start.subs(t, q - 1) + k - 1
        if (sp.expand(start - first - t * step) != 0 or not nonnegative(first - 1)
                or not nonnegative(step - k) or not nonnegative(n - last_cell)):
            raise Uncertified("The selected windows are not certified disjoint and in bounds.")

    N, V, M = n**d, k**d, q**d
    T = (n - k + 1)**d  # Number of entries in every deck, including duplicates.
    if not nonnegative(N - T):
        raise Uncertified("The deck entry count is not certified to be at most the grid size.")

    # Let X be the ordered tuple of selected windows. Its M*V cells are
    # distinct, so their joint mass is a product; summing its negative
    # log against that product gives H(X) = M*V*h.
    # Given any deck, X has at most T**M possibilities. For conditional
    # masses p_x > 0, concavity gives sum p_x log(1/p_x) <= log(sum p_x/p_x).
    # Thus H(X|D) <= M*log(T). Factoring joint masses in both orders gives
    # H(D) = H(X) - H(X|D) + H(D|X) >= M*(V*h - log(T)).
    eps = sp.Symbol("epsilon", positive=True)
    log_T_cap = V * h / (1 + eps)  # log(T) <= log(N) <= this by the threshold.
    gain_per_selected_cell = sp.cancel((V * h - log_T_cap) / V)

    text = w[f"lower_bound_on_H(D)/n^{d}"]
    claim = expression(text.replace("H(pi)", "h"), {"epsilon": eps, "h": h}, True)
    needed_fraction = sp.cancel(claim / gain_per_selected_cell)
    if not needed_fraction.is_Rational or needed_fraction <= 0:
        raise Uncertified("The claimed bound is not a positive constant fraction of the entropy gain.")
    if not nonnegative(M * V - needed_fraction * N):
        raise Uncertified("The selected cells do not certify the claimed lower bound.")

    return (f"For every fixed epsilon > 0 the disjoint windows give H(D)/n^{d} "
            f">= {text} > 0 independently of n and k, ruling out convergence to zero.")


if __name__ == "__main__":
    try:
        reason = check(json.loads(WITNESS))
    except Uncertified as exc:
        print(json.dumps({"refutes": False, "reason": str(exc)}))
    else:
        print(json.dumps({"refutes": True, "reason": reason}))
```
