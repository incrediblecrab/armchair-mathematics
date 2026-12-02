```python
from functools import cache
import sympy as sp
from sympy.polys.rings import ring

R, q, x = ring("q,x", sp.ZZ)
zero, one = R.zero, R.one

@cache
def gaussian(h, i):
    if i < 0 or i > h:
        return zero
    if i == 0 or i == h:
        return one
    return gaussian(h-1, i-1) + q**i * gaussian(h-1, i)

def rank(t):
    i, j, s = t
    return i + j - s

types = sorted(((i, j, s) for s in (0, 1)
                for i in range(s, 3+s) for j in range(s, 3+s)),
               key=lambda t: (rank(t), t))
n = len(types)
r = list(map(rank, types))

def component(i, s, h, u):
    if s > u:
        return zero
    if not u:
        return gaussian(h, i)
    if s:
        return gaussian(h-1, i-1)
    return q**i * gaussian(h-1, i)

def incidence(lo, hi):
    i, j, s = lo
    h, k, u = hi
    return component(i, s, h, u) * component(j, s, k, u)

# Z[a][b] counts lower flats of type a inside one fixed flat of type b.
Z = [[incidence(a, b) for b in types] for a in types]

@cache
def flags(b, mask):
    if not mask:
        return one
    k = mask.bit_length()
    rest = mask ^ (1 << (k-1))
    return sum((Z[a][b] * flags(a, rest) for a in range(b) if r[a] == k), zero)

f = [flags(n-1, m) for m in range(16)]
beta = f.copy()
for bit in (1, 2, 4, 8):
    for m in range(16):
        if m & bit:
            beta[m] -= beta[m ^ bit]

A, P, Q, S, C = (beta[m] for m in (15, 11, 14, 13, 10))
B = P + Q + S

# Independent symbolic computation from Definitions 2.4, 2.8 and 3.1.
# Type aggregation preserves convolution: sum over the intermediate type.
mu = [[zero for _ in types] for _ in types]
H = [one] + [zero for _ in range(n-1)]
for j in range(n):
    mu[j][j] = one
    for i in range(j):
        mu[i][j] = -sum((mu[i][k]*Z[k][j] for k in range(i, j)), zero)
        revchi = sum((mu[i][k]*Z[k][j]*x**(r[k]-r[i])
                      for k in range(i, j+1)), zero)
        Kij = (-1)**(r[j]-r[i]) * revchi.exquo(x-one)
        H[j] += H[i] * Kij

assert H[-1] == A*(1+x)**4 + B*x*(1+x)**2 + C*x**2
v = q.as_expr()
for name, p in zip(("A", "B", "C", "beta124", "beta234", "beta134", "-G(-1)"),
                   (A, B, C, P, Q, S, B-A-C)):
    print(name, "=", sp.factor(p.as_expr()))

a, b, c = [p.as_expr() for p in (A, B, C)]
ratio = sp.cancel(b**2/(a*c))
print("B^2/(AC) limit:", sp.limit(ratio, v, sp.oo))
for label, expr in [("B^2-4AC", b*b-4*a*c), ("B^2-16AC", b*b-16*a*c)]:
    poly = sp.Poly(expr, v).shift(2)
    print(label, "coefficients in ascending powers of q-2:", poly.all_coeffs()[::-1])

for m, label in [(11, "E[a]"), (14, "E[b]"), (15, "E[ab]")]:
    moment = sp.cancel(f[m].as_expr()/f[10].as_expr())
    print(label, "over all incident line-hyperplane pairs:", moment,
          "limit:", sp.limit(moment, v, sp.oo))
print("q=2 kernel H*:", H[-1].as_expr().subs(v, 2).expand())
```
