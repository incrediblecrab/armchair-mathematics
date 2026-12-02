```python
from functools import cache
from math import comb, factorial
import sympy as sp

N = sp.symbols("N")
layers = [(u, k-u) for k in range(11) for u in range(k+1)]

@cache
def Q(n):
    # P_n at x=1, retaining total shape degree <= 10.
    f = dict.fromkeys(layers, 0)
    f[0, 0] = 1
    for h in range(1, n):
        for u, v in reversed(layers):
            f[u, v] += h*f.get((u-1, v), 0) + (n-h)*f.get((u, v-1), 0)
    return f

def coeff_product(f, g, u, v):
    return sum(f[p, q]*g[u-p, v-q] for p in range(u+1) for q in range(v+1))

@cache
def K(i, j):
    return {(u, v): Q(i+j)[u, v] - coeff_product(Q(i), Q(j), u, v)
            for u, v in layers}

def competing(j):
    return (coeff_product(K(18, j), K(19, j+1), 5, 5),
            coeff_product(K(18, j+1), K(19, j), 5, 5))

def differences(values):
    out = []
    while values:
        out.append(values[0])
        values = [b-a for a, b in zip(values, values[1:])]
    return out

def poly(expr):
    return sp.Poly(expr, N, domain=sp.QQ)

def interpolate(values):
    result, basis = poly(0), poly(1)
    for k, c in enumerate(differences(list(values))):
        result += basis.mul_ground(sp.Rational(c, factorial(k)))
        basis *= poly(N-1-k)
    return result

# Degree <= 2k for the kth layer of Q(n): the jth power sum of
# ha+(n-h)b has degree <= j+1 in n, and Newton's identities apply.
# Thus 21 nodes suffice for either product at total shape degree 10,
# without assuming the predicted cancellations.
nodes = range(1, 22)
diag, off = map(interpolate, zip(*(competing(j) for j in nodes)))
gap = diag - off
quotient, rem = gap.div(poly(N*(N+1)))
print("degrees (diagonal, off, gap, quotient):",
      [p.degree() for p in (diag, off, gap, quotient)])
print("leading coefficients:", [p.LC() for p in (diag, off, gap, quotient)])
print("division remainder:", rem.as_expr())
den, numerator = quotient.clear_denoms(convert=True)
print("quotient denominator:", den)
print("quotient numerators, ascending powers of N:", numerator.all_coeffs()[::-1])
for j in (1, 22, 42, 100):
    d, o = competing(j)
    assert (diag.eval(j), off.eval(j)) == (d, o)
    print("N, exact gap, off/diagonal:", j, d-o, sp.Rational(o, d))

for i in (18, 19):
    for u, v in layers[1:]:
        k = u+v
        c = differences([K(i, j)[u, v] for j in nodes])
        predicted = sp.Rational(i*comb(k, u), 2**(k-1)*factorial(k-1))
        assert not any(c[2*k:])
        assert sp.Rational(c[2*k-1], factorial(2*k-1)) == predicted
print("Centered-entry leading terms verified for both rows and every layer 1..10.")
```
