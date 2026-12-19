```python
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb
import sympy as sp

A, B, C, z = xs = sp.symbols("A B C z")
seed = dict(zip(((0, 2), (2, 4), (0, 4), (0, 5)), xs))
target = ((1, 3), (3, 5), (1, 5), (1, 6))

def crosses(e, f):
    i, j = e
    k, l = f
    return i < k < j < l or k < i < l < j

assert all(not crosses(e, f) for e in target for f in target)

@cache
def p(i, j):
    if i > j:
        return p(j, i)
    if j == i + 1 or (i, j) == (0, 6):
        return sp.Integer(1)
    if (i, j) in seed:
        return seed[i, j]
    k, l = next(e for e in seed if crosses((i, j), e))
    return sp.cancel((p(i, k)*p(j, l) + p(i, l)*p(j, k)) / seed[k, l])

steps = []
for e, den in zip(target, (A*B, B*C, A*C, A*C*z)):
    num, actual_den = sp.fraction(p(*e))
    assert actual_den == den
    print("p%s =" % (e,), num, "/", den)
    terms = sp.Poly(num, *xs).terms()
    assert all(x in (0, 1) for (x, y, h, t), w in terms)
    steps.append([(1-x, y, h, t, int(w)) for (x, y, h, t), w in terms])

# State: A deficit relative to the number of factors, B degree, C degree, z degree.
# All increments are nonnegative, so discarding an overshoot is exact.
def multiply(poly, terms):
    out = Counter()
    for (u, i, h, t), v in poly.items():
        for du, di, dh, dt, w in terms:
            if u+du <= 2 and h+dh <= 2 and t+dt <= 1:
                out[u+du, i+di, h+dh, t+dt] += v*w
    return out

def row(poly):
    return {i: v for (u, i, h, t), v in poly.items() if (u, h, t) == (2, 2, 1)}

def formula(a, b, c, d):
    g = c+d
    return ((a+b)*g, d*(a*(g-1)+(b+g-1)*(a+b)-b), comb(d, 2)*a*(b+g-2))

one = {(0, 0, 0, 0): 1}
counts = Counter()
best = None

def scan(powers, poly):
    global best
    if len(powers) < 4:
        for k in range(13):
            scan(powers+(k,), poly)
            if k < 12:
                poly = multiply(poly, steps[len(powers)])
        return
    actual = row(poly)
    L, D, R = formula(*powers)
    assert actual == {i: v for i, v in enumerate((L, D, R)) if v}, (powers, actual)
    counts[len(actual)] += 1
    if L*R:
        assert D*D > 8*L*R
        record = (Fraction(D*D, L*R), powers, (L, D, R))
        if best is None or record < best:
            best = record

scan((), one)
print("0..12 in each power:", sum(counts.values()), "rows; support sizes:", sorted(counts.items()))
print("least positive-endpoint ratio, powers, row:", best)

a, b, c, d, m = sp.symbols("a b c d m", integer=True, nonnegative=True)
g = c+d
s = b+g-2
X, Y = a*(g-1), (a+b)*s+a
L, D, R = (a+b)*g, d*(a*(g-1)+(b+g-1)*(a+b)-b), d*(d-1)*a*s/2
certificate = d**2*(X-Y)**2 + 4*d**2*a*X + 4*d*a*c*(a+b)*s
print("symbolic residual D^2 - 8LR - certificate:", sp.expand(D**2-8*L*R-certificate))
family = [sp.factor(v.subs({a:m, b:1, c:m, d:m})) for v in (L, D, R)]
ratio = sp.factor(family[1]**2/(family[0]*family[2]))
print("family (m,1,m,m):", family, "ratio:", ratio, "limit:", sp.limit(ratio, m, sp.oo))
```
