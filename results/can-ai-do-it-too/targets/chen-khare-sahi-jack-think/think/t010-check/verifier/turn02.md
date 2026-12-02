```python
from collections import Counter
from functools import cache
from math import factorial, prod
import sympy as s

def parts(d, cap):
    if not d:
        yield ()
    for k in range(min(d, cap), 0, -1):
        for t in parts(d-k, k):
            yield (k,) + t

def sortpart(a):
    return tuple(sorted(a, reverse=True))

@cache
def distinct(a):
    # Ordered sum over distinct variable indices, expressed in power sums.
    if not a:
        return {(): 1}
    r, t = a[0], a[1:]
    h = Counter({sortpart((r,)+b): v for b, v in distinct(t).items()})
    for i, k in enumerate(t):
        h.subtract(distinct(sortpart(t[:i]+(k+r,)+t[i+1:])))
    return h

def monomial(a, basis):
    h = distinct(a)
    multiplicity = prod(factorial(k) for k in Counter(a).values())
    return s.Matrix([s.Rational(h.get(b, 0), multiplicity) for b in basis])

def z(a):
    return prod(k**v * factorial(v) for k, v in Counter(a).items())

def dominates(a, b):
    return sum(a) == sum(b) and all(sum(a[:k]) >= sum(b[:k]) for k in range(1, 6))

basis = list(parts(5, 5))
G = s.diag(*(z(a)*s.Rational(3, 4)**len(a) for a in basis))
ones = s.Matrix([5**len(a) for a in basis])
L = s.Matrix([(-1)**(5-len(a)) for a in basis])
M = s.Matrix.hstack(*(monomial(a, basis) for a in basis))

def normalized_jack(a):
    # Orthogonal projection off all strictly lower monomials, Eqs. (2.8)-(2.10).
    lower = [monomial(b, basis) for b in basis if a != b and dominates(a, b)]
    B = s.Matrix.hstack(*lower)
    m = monomial(a, basis)
    q = m - B * (B.T*G*B).inv() * B.T*G*m
    assert B.T*G*q == s.zeros(len(lower), 1)
    print(a, "P(ones), L(P), L(normalized P):",
          ones.dot(q), L.dot(q), L.dot(q)/ones.dot(q))
    return q/ones.dot(q)

a, b = (3, 2), (3, 1, 1)
assert dominates(a, b)
F = normalized_jack(a) - normalized_jack(b)
print("F in monomials:", list(M.inv()*F))
print("L on monomials:", list(L.T*M))
print("F(ones), L(F):", ones.dot(F), L.dot(F))

# Verify the Schur sign rule directly from (2.8): in each required degree,
# L is Hall pairing at sigma=1 with the single-column Schur polynomial.
for d in range(1, 6):
    shapes = list(parts(d, d))
    column = monomial((1,)*d, shapes)
    hall = s.diag(*(z(t) for t in shapes))
    signs = s.Matrix([(-1)**(d-len(t)) for t in shapes])
    assert hall*column == signs and signs.dot(column) == 1
print("Degrees 1 through 5: L(s_column)=1; L(s_noncolumn)=0 by orthogonality.")
```
