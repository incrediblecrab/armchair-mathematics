```python
from itertools import product
from math import factorial
import sympy as sp
from sympy.polys.rings import ring

# Full coordinates are encoded by their singleton rank caps.
cap = (2, 2, 3, 3)
def block_rank(J):
    k = J.bit_count()
    p = 0 if k == 0 else 2 if k == 1 else 3 if k == 2 and J != 12 else 4
    return p + (J & 12).bit_count()

b = [block_rank(J) for J in range(16)]
assert all(b[A] + b[B] >= b[A | B] + b[A & B] for A in range(16) for B in range(16))
assert all(0 <= b[J | (1 << i)] - b[J] <= cap[i] for J in range(16) for i in range(4))

# Clipping at cap preserves rank: any minimizing J can absorb a
# saturated coordinate at a cost no greater than its outside count.
def rank(u):
    return min(b[J] + sum(u[i] for i in range(4) if not J & (1 << i)) for J in range(16))

r = {}
for u in product(*(range(c + 1) for c in cap)):
    d = rank(u)
    if all(u[i] == cap[i] or rank(u[:i] + (u[i] + 1,) + u[i+1:]) > d for i in range(4)):
        r[u] = d
assert r[cap] == 6
print("flat orbit counts by rank:", [list(r.values()).count(d) for d in range(7)])

R, s, t = ring("s,t", sp.QQ)
sizes = (s + 4, s + 4, t + 4, t + 4)
def mult(u, v):
    z = R.one
    for i in range(4):
        if v[i] != cap[i]:
            k = v[i] - u[i]
            for j in range(k):
                z = z * (sizes[i] - u[i] - j)
            z = z * sp.QQ(1, factorial(k))
    return z

# Write L=(zeta^rev)^sgn and K=(chi^rev)^sgn=L^{-1} zeta^sgn.
# Since -bar(K)=(x I-K)/(x-1), the defining equation becomes
#   [(x L-zeta^sgn)/(x-1)] H* = L.
# Its left matrix has interval entries (-1)^d (1+x+...+x^d).
# Solve its top column over Q[s,t][x]/(x^3), including orbit multiplicities.
H = {}
for u in sorted(r, key=r.get, reverse=True):
    e = 6 - r[u]
    q = [R.zero for _ in range(3)]
    if e < 3:
        q[e] = (-1)**e * R.one
    for v, hv in H.items():
        if not all(a <= c for a, c in zip(u, v)):
            continue
        d = r[v] - r[u]
        assert d > 0
        z = (-1)**d * mult(u, v)
        for k in range(3):
            q[k] = q[k] - z * sum(hv[k-j] for j in range(min(d, k) + 1))
    H[u] = q

h0, h1, h2 = H[(0, 0, 0, 0)]
g = [h0, h1 - 5*h0, h2 - 3*h1 + 5*h0]
D = g[1]**2 - 4*g[0]*g[2]
S, T = sp.symbols("s t")
def poly(f):
    return sp.Poly(f.as_expr(), S, T)

for i, f in enumerate(g):
    P = poly(f)
    print("gamma", i, "rows in (m-4), columns in (n-4):",
          [[P.nth(a, c) for c in range(P.degree(T)+1)] for a in range(P.degree(S)+1)])

P = poly(D)
rows = [[P.nth(a, c) for c in range(P.degree(T)+1)] for a in range(P.degree(S)+1)]
print("D bidegree:", P.degree_list(), "row minima:", [min(row) for row in rows])
print("D negative coefficient positions:", [(i,j) for i,row in enumerate(rows) for j,v in enumerate(row) if v < 0])
for m, n in [(4,4), (4,20), (20,4), (20,20)]:
    def at(f):
        return f.as_expr().subs({S:m-4, T:n-4})
    print((m,n), "h[0:3]", list(map(at, (h0,h1,h2))), "D", at(D))
```
