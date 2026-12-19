```python
from fractions import Fraction as F
from math import gcd
import sympy as sp

# W(G2) = S3 x {+1,-1} acts on torus coordinates (a,b,c),
# with a+b+c=0 in additive exponent notation. The six weights are ±a,±b,±c.
types = [("id", (0, 1, 2), 1), ("12", (1, 0, 2), 3), ("123", (1, 2, 0), 2)]
basis = ((1, 0), (0, 1), (-1, -1))

def torus_count(q, p, sign):
    # Rationality is q*x_i = sign*x_{p(i)} modulo 1.
    (a, b), (c, d) = [
        tuple(q * int(i == j) - sign * basis[p[i]][j] for j in range(2))
        for i in range(2)
    ]
    n = abs(a*d - b*c)
    # Columns of the adjugate generate all solutions with denominator n.
    gens = ((d, -c), (-b, a))
    seen = {(0, 0)}
    todo = [(0, 0)]
    missed = 0
    while todo:
        u, v = todo.pop()
        x = (u, v, -u-v)
        assert all((q*x[i] - sign*x[p[i]]) % n == 0 for i in range(3))
        # An inverse is in F_q iff the eigenvalue itself is.
        missed += all((q-1)*k % n != 0 for k in x)
        for h, k in gens:
            y = ((u+h) % n, (v+k) % n)
            if y not in seen:
                seen.add(y)
                todo.append(y)
    assert len(seen) == n
    return n, missed

target = F(89, 325)
for q in (4, 8, 16, 32, 64):
    delta = two = F(0)
    for name, p, class_size in types:
        for sign in (1, -1):
            n, missed = torus_count(q, p, sign)
            mass = F(class_size * missed, 12 * n)
            delta += mass
            if name == "123":
                two += mass
                assert n == q*q + sign*q + 1
                assert n - missed == (gcd(3, q-1) if sign == 1 else 1)
            if q == 4:
                print("q=4 type, sign, |T|, missed, weighted mass:",
                      name, sign, n, missed, mass)
    order = q**6 * (q**6 - 1) * (q*q - 1)
    count = delta * order
    assert count.denominator == 1
    print("q, degree, two-type bound, exact delta, D, |G|:",
          q, (q**6-1)//(q-1), two, delta, count, order)

x = sp.symbols("x", nonnegative=True)
q = 4 + x
floor = (2 - 3/(q*q+q+1) - 1/(q*q-q+1))/6
print("uniform floor at q=4:", floor.subs(x, 0))
print("uniform floor at q=4+x minus 27/91:", sp.factor(floor - sp.Rational(27, 91)))
print("27/91 minus target:", F(27, 91) - target)
```
