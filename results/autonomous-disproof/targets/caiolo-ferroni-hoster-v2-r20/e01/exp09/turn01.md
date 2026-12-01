```python
from functools import cache
from fractions import Fraction
from math import comb
import sympy as sp

# Props. 4.6-4.7: for gap d the subflat multiplier is
# (-1)^(d+1) [d+1]_x for F*, or (-1)^(d+1) [d]_x for H*.
def subflat_sum(delta, U, V, r, a, b, dual_chow):
    out = [0] * (r + 1 - int(dual_chow))
    for e in range(delta + 1):
        for u in range(min(U, r - 1 - e) + 1):
            for v in range(min(V, r - 1 - e - u) + 1):
                d = r - e - u - v
                m = comb(U, u) * comb(V, v)
                if delta and not e:
                    m *= a**u * b**v
                if d % 2 == 0:
                    m = -m
                for i, c in enumerate(aug(e, u, v, a, b)):
                    for j in range(d + 1 - int(dual_chow)):
                        out[i+j] += m*c
    return tuple(out)

@cache
def aug(e, u, v, a, b):
    r = e + u + v
    return subflat_sum(e, u, v, r, a, b, False) if r else (1,)

@cache
def gamma(p, q, a, b):
    assert p+q >= 7
    H = subflat_sum(1, p, q, 7, a, b, True)
    g = []
    for i in range(4):
        g.append(H[i] - sum(g[k]*comb(6-2*k, i-k) for k in range(i)))
    assert H == tuple(sum(g[k]*comb(6-2*k, i-k)
                          for k in range(4) if k <= i <= 6-k)
                      for i in range(7))
    return tuple(g)

def disc(g):
    A, B, C, D = g
    return B*B*C*C - 4*A*C**3 - 4*B**3*D - 27*A*A*D*D + 18*A*B*C*D

g = gamma(6, 1, 2, 3)
slope = tuple(y-x for x,y in zip(g, gamma(6, 1, 2, 4)))
t = sp.Symbol("t")
print("ray (p,q,a,b)=(6,1,2,3+t): gamma at 0, slope:", g, slope)
print("discriminant, ascending powers of t:",
      sp.Poly(disc(tuple(x+t*y for x,y in zip(g,slope))), t).all_coeffs()[::-1])

# A proper chain uses at most six spokes. Its point choices contribute
# the product of the sizes on its largest hub-free flat. Thus gamma is
# symmetric multiaffine in spoke sizes, and the coefficient of a fixed
# product of k size deviations is polynomial of degree <=6-k in n=p+q:
# after fixing the k spokes, at most 6-k additional spokes are chosen.
# Compute its exact Newton expansion around n=7, using deviations from 2.
def difference(values):
    while len(values) > 1:
        values = [tuple(b-a for a,b in zip(x,y)) for x,y in zip(values, values[1:])]
    return values[0]

@cache
def marked(n, k):
    return difference([gamma(n-m, m, 2, 3) for m in range(k+1)])

rows = {(k,j): difference([marked(7+i, k) for i in range(j+1)])
        for k in range(7) for j in range(7-k)}

def reconstruct(p, q, a, b):
    E = [sum(comb(p,u)*comb(q,k-u)*(a-2)**u*(b-2)**(k-u)
             for u in range(k+1)) for k in range(7)]
    out = [0]*4
    for (k,j), v in rows.items():
        w = E[k]*comb(p+q-7, j)
        for i in range(4):
            out[i] += w*v[i]
    return tuple(out)

for params in [(1,6,2,20), (3,5,4,31), (11,8,7,12), (53,1,13,101)]:
    assert gamma(*params) == reconstruct(*params)

def scaled(g, z):
    a,b,c,d = g
    m,n = z.numerator,z.denominator
    return a*n**3 + b*m*n*n + c*m*m*n + d*m**3

# Look for a common pair of rational separators certifying every
# nonnegative combination of the 28 cubics, not just the sampled rays.
grid = sorted({Fraction(-m,n) for m in range(1,33) for n in range(1,65)},
              key=lambda z: (abs(z.numerator)+z.denominator, z))
plus = [z for z in grid if all(scaled(v,z)>0 for v in rows.values())]
minus = [z for z in grid if all(scaled(v,z)<0 for v in rows.values())]
pair = next(((l,r) for l in plus for r in minus if l < r), None)
print("common separators:", pair)
print("minimum constant and leading coefficients:",
      min(v[0] for v in rows.values()), min(v[3] for v in rows.values()))
if pair:
    l,r = pair
    print("minimum signed scaled evaluations at separators:",
          min(scaled(v,l) for v in rows.values()),
          min(-scaled(v,r) for v in rows.values()))
for k in range(7):
    print("Newton cubics k =", k, [rows[k,j] for j in range(7-k)])

count = 0
best = None
for p in (1,2,3,4,5,6,7,10,20,50,100):
    for q in (1,2,3,4,5,6,7,10,20,50,100):
        if p+q < 7:
            continue
        for a in (2,3,5,10,50):
            for gap in (1,2,5,20,100,10**6):
                b = a+gap
                v = reconstruct(p,q,a,b)
                D = disc(v)
                count += 1
                item = (Fraction(D, v[1]**2*v[2]**2), (p,q,a,b), v, D)
                if best is None or item < best:
                    best = item
                if D < 0:
                    assert v == gamma(p,q,a,b)
                    print("COUNTEREXAMPLE:", (p,q,a,b), v, D)
                    raise SystemExit
print("grid count; smallest normalized discriminant, parameters, gamma, discriminant:",
      count, best)
```
