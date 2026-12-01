```python
import json
from fractions import Fraction

import sympy as sp


WITNESS = r'''{"n": 2, "w": [1, 1], "d0": 2, "g": [{"coefficient": 1, "exponents": [2, 0]}, {"coefficient": 1, "exponents": [0, 2]}], "e": 3}'''


def positive_integer(value):
    return type(value) is int and value >= 1


def check(data):
    n, w, e = data["n"], data["w"], data["e"]
    if not positive_integer(n) or len(w) != n or not all(map(positive_integer, w)):
        return False, "The dimension or weights do not satisfy the hypotheses."
    if not positive_integer(e):
        return False, "The chosen e is not a positive integer."

    xs = sp.symbols(f"x0:{n}")
    g = sp.S.Zero
    for term in data["g"]:
        c, a = term["coefficient"], term["exponents"]
        if type(c) is not int or len(a) != n or any(type(k) is not int or k < 0 for k in a):
            return False, "A term is not a valid integer-coefficient monomial."
        g += c * sp.prod(x**k for x, k in zip(xs, a))

    poly = sp.Poly(g, *xs, domain=sp.QQ)
    degrees = {
        sum(weight * k for weight, k in zip(w, exponents))
        for exponents, coeff in poly.terms() if coeff != 0
    }
    if len(degrees) != 1:
        return False, "The nonzero monomials do not determine a single weighted degree."
    d = degrees.pop()
    if not positive_integer(data["d0"]) or d != data["d0"]:
        return False, "The declared degree is not the computed positive weighted degree."

    gradient = [sp.diff(g, x) for x in xs]
    origin = dict.fromkeys(xs, 0)
    if any(p.subs(origin) != 0 for p in gradient):
        return False, "The origin is not a common zero of the partial derivatives."

    t = sp.Dummy("t")
    for x in xs:
        # t*x = 1 restricts to x != 0; the unit ideal certifies no complex solution.
        basis = sp.groebner([*gradient, t*x - 1], t, *xs, domain=sp.QQ)
        if not basis.contains(sp.S.One):
            return False, "The partial derivatives have a common zero away from the origin."

    selected = [a for a in w if a % e != 0 and (d - a) % e != 0]
    lhs = sum((Fraction(a % e, e) for a in selected), Fraction(0))
    rhs = (1 + Fraction(d % e, e)) * Fraction(sum(selected), d)
    if lhs < rhs:
        return True, f"The hypotheses hold, but the left side {lhs} is less than the right side {rhs}."
    return False, f"The left side {lhs} is at least the right side {rhs}."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
