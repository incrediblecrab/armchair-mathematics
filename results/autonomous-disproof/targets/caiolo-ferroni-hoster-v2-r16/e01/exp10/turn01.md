```python
import sympy as sp
from functools import cache
from sympy.polys.rings import ring

R, p, k = ring("p,k", sp.ZZ)
zero, one = R.zero, R.one
types = [(w, j) for w in range(7) for j in range(3) if 0 <= w-j <= 4]
n = len(types)
assert n == 15

@cache
def gaussian(a, b):
    if not 0 <= b <= a:
        return zero
    if b == 0 or b == a:
        return one
    return gaussian(a-1, b-1) + p**b * gaussian(a-1, b)

def count(t, s):
    w, j = types[t]
    u, i = types[s]
    if i > j or u-i > w-j:
        return zero
    c = k if (j, i) == (2, 1) else gaussian(j, i)
    return c * gaussian(w-j, u-i) * p**(i*(w-j-u+i))

# Rows fix the upper flat; columns sum over lower flats of one type.
# Therefore incidence convolution is represented in reverse matrix order.
Z = [[count(t, s) for s in range(n)] for t in range(n)]
M = [[zero for s in range(n)] for t in range(n)]
for t in range(n):
    assert Z[t][t] == one and not any(Z[t][t+1:])
    M[t][t] = one
    for s in range(t):
        M[t][s] = -sum((Z[t][m]*M[m][s] for m in range(s, t)), zero)

# chi^rev = mu^rev * zeta, represented by Z @ M^rev.
# Form the signed kernel, divide off-diagonal entries by x-1,
# and solve (-bar_kernel) H = I for the bottom column.
H = [[one]]
for t in range(1, n):
    w = types[t][0]
    h = [zero]*w
    for s in range(t):
        u = types[s][0]
        d = w-u
        if d == 0:
            continue
        q = [zero]*(d+1)
        for m in range(s, t+1):
            a = types[m][0]-u
            q[a] = q[a] + (-1)**d * Z[t][m]*M[m][s]
        assert sum(q, zero) == zero
        b = zero
        for a in range(d):
            b = b-q[a]
            for i, v in enumerate(H[s]):
                h[a+i] = h[a+i] + b*v
    H.append(h)

h = H[-1]
assert h == h[::-1]
g0 = h[0]
g1 = h[1]-5*g0
g2 = h[2]-10*g0-3*g1
G = (g0, g1, g2)  # C(t) = g0*t^2 + g1*t + g2
assert all(all(mon[1] <= 1 for mon in g) for g in G)
D = g1**2-4*g0*g2
P, K, Y = sp.symbols("p k y")
dy = sp.Poly(D.as_expr().subs(K, Y+2), Y)
assert dy.degree() <= 2
ds = [sp.Poly(dy.nth(i), P) for i in range(3)]

print("C coefficients in descending order:")
for g in G:
    print(sp.collect(g.as_expr(), K, sp.factor))
print("D(p,2+y), coefficients in ascending y:")
for f in ds:
    print(sp.factor(f.as_expr()))
    shifted = sp.Poly(f.as_expr().subs(P, P+2), P)
    print("  degree, minimum coefficient in p-2, constant:",
          shifted.degree(), min(shifted.all_coeffs()), shifted.nth(0))

def coeffs(f):
    return [int(a) for a in f.all_coeffs()]

def horner(cs, x):
    v = 0
    for c in cs:
        v = v*x+c
    return v

dc = list(map(coeffs, ds))
def gamma_at(q, ell):
    return tuple(int(g.as_expr().subs({P:q, K:ell})) for g in G)

primes = list(sp.primerange(2, 10001))
locations = {"left":0, "right":0, "interior":0}
for q in primes:
    c, b, a = [horner(row, q) for row in dc]
    # y=k-2 ranges from 0 to p-1, inclusive.
    candidates = {0, q-1}
    if a > 0:
        v = (-b)//(2*a)
        candidates.update(z for z in (v, v+1) if 0 <= z <= q-1)
    val, y = min(((a*z+b)*z+c, z) for z in candidates)
    locations["left" if y == 0 else "right" if y == q-1 else "interior"] += 1
    if q <= 7 or val < 0:
        gs = gamma_at(q, y+2)
        assert val == gs[1]**2-4*gs[0]*gs[2]
        print("p, minimizing k, C coefficients, discriminant:", q, y+2, gs, val)
    if val < 0:
        print("COUNTEREXAMPLE")
        break
else:
    print("No negative minimum;", len(primes), "primes;", locations)
```
