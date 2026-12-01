```python
import json
from math import isqrt, prod

from sympy import Add, Matrix, Rational, expand, pi, radsimp, sqrt, tan


WITNESS = '{"k": 10, "vertices": [[0, 0], [10, 0], [10, 10], [1, 10], [0, 9]]}'


def orient(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


def is_simple(vertices, edges):
    if len(set(vertices)) != len(vertices):
        return False

    for i, (a, b) in enumerate(edges):
        # Exclude endpoint contacts and collinear overlaps beyond shared endpoints.
        for p in vertices:
            if p not in (a, b) and orient(a, b, p) == 0:
                if all(min(x, y) <= z <= max(x, y) for x, y, z in zip(a, b, p)):
                    return False

        for c, d in edges[:i]:
            if (orient(a, b, c) * orient(a, b, d) < 0
                    and orient(c, d, a) * orient(c, d, b) < 0):
                return False
    return True


def strictly_positive(expr):
    # For this witness, expansion collects rational multiples of distinct
    # squarefree radicals, so exact equality is detected before bounding.
    expr = expand(expr)
    if expr == 0:
        return False

    terms = []
    for term in Add.make_args(expr):
        coeff, radical = term.as_coeff_Mul()
        d = radical**2
        if not (coeff.is_Rational and d.is_Integer and d > 0 and radical == sqrt(d)):
            raise ArithmeticError(f"Unexpected radical term: {term}")
        terms.append((coeff, int(d)))

    error = sum(abs(c) for c, _ in terms)
    scale = 1
    while True:
        # Each isqrt differs from scale*sqrt(d) by less than one.
        z = sum(c * isqrt(d * scale**2) for c, d in terms)
        if z > error:
            return True
        if z < -error:
            return False
        scale *= 2


def check(witness):
    vertices = [tuple(p) for p in witness["vertices"]]
    n = len(vertices)
    edges = list(zip(vertices, vertices[1:] + vertices[:1]))
    if n < 3 or not is_simple(vertices, edges):
        return False, "The vertices do not define a simple polygon."

    area = Rational(abs(sum(x*v - y*u for (x, y), (u, v) in edges)), 2)
    if area == 0:
        return False, "The polygon has zero area."

    # Nonzero area rules out a line, so a column dependence here is
    # precisely a circle equation with nonzero coefficient on x²+y².
    if Matrix([[x*x + y*y, x, y, 1] for x, y in vertices]).rank() < 4:
        return False, "All vertices lie on one circle."

    sides = [sqrt((x-u)**2 + (y-v)**2) for (x, y), (u, v) in edges]
    L = sum(sides)
    factors = [L - 2*a for a in sides]
    if not all(strictly_positive(f) for f in factors):
        return False, "The definition of P does not give a positive real value."

    # P² = p2_num/p2_den and phi0² = 1/ref_den.
    p2_num = prod(factors)
    p2_den = 16 * L**(n - 4)
    ref_den = n**2 * radsimp(tan(pi/n)**2) * (1 - Rational(2, n))**n
    if strictly_positive(area**2 * p2_den * ref_den - p2_num):
        return True, "The polygon is simple, nondegenerate, and noncyclic, yet phi is strictly greater than phi0."
    return False, "The polygon does not satisfy the strict inequality phi > phi0."


if __name__ == "__main__":
    refutes, reason = check(json.loads(WITNESS))
    print(json.dumps({"refutes": refutes, "reason": reason}))
```
