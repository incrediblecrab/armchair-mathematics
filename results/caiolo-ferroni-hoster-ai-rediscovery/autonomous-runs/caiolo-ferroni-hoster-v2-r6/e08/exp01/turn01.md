```python
from functools import cache
from itertools import product
import sympy as sp

q, t = sp.symbols("q t")  # t = number of retained affine points
N = 1 + q + q**2 + q**3 + q**4

@cache
def gb(a, b):
    if b == 0 or a == b:
        return sp.Integer(1)
    return sp.expand(gb(a-1, b-1) + q**b * gb(a-1, b))

f = {}
for mask in range(16):
    prev, count = 0, 1
    for j in range(1, 5):
        if mask & (1 << (j-1)):
            count *= (N-q**4+t) if j == 1 else gb(5-prev, j-prev)
            prev = j
    f[mask] = sp.expand(count)

def beta(mask):
    return sp.expand(sum((-1)**((mask ^ u).bit_count()) * f[u]
                         for u in range(16) if (mask & u) == u))

A = beta(15)
B = sum(beta(15 ^ i) for i in (1, 2, 4))
C = beta(10)
a, b, h = A.coeff(t), B.coeff(t), B.subs(t, 0)
assert sp.expand(A-a*t) == sp.expand(B-b*t-h) == 0
assert sp.expand(C-(N-1)**2) == 0
P = sp.cancel((b*h-2*a*C)/q**6)
assert sp.Poly(P, q).LC() > 0 and min(sp.Poly(P, q).all_coeffs()) >= 0
assert sp.expand(B**2-8*A*C-(b*t-h)**2-4*t*q**6*P) == 0
print("A/t, B slope, B intercept, C:", *(sp.factor(v) for v in (a, b, h, C)))
print("P =", P.expand())
print("sharp continuous lower bound for R =", sp.factor(b*h/(a*C)))
print("optimal t/q^4 limit =", sp.limit(h/(b*q**4), q, sp.oo))
print("first correction q*(continuous bound-2) =", sp.limit(q*(b*h/(a*C)-2), q, sp.oo))

# Independent literal incidence inversion on the q=3, S={0} restriction.
p = 3
pg = [v for v in product(range(p), repeat=5) if next((z for z in v if z), 0) == 1]
pts = [v for v in pg if v[0] == 0 or 0 in v[1:]]
top = (1 << len(pts))-1
flats = {top}
for v in pg:
    hyper = sum(1 << i for i, w in enumerate(pts) if sum(a*b for a,b in zip(v,w)) % p == 0)
    flats.update([F & hyper for F in flats])
F = sorted(flats, key=lambda x: (x.bit_count(), x))
up = [[j for j in range(i+1, len(F)) if F[i] & F[j] == F[i]] for i in range(len(F))]
r = [0]*len(F)
for i, row in enumerate(up):
    for j in row:
        r[j] = max(r[j], r[i]+1)
H = [None]*len(F)
H[-1] = [1]
for s in reversed(range(len(F)-1)):
    rev = {w:[0]*(r[w]-r[s]+1) for w in [s]+up[s]}
    for u in [s]+up[s]:
        mu = 1 if u == s else -sum(rev[u])
        j = r[u]-r[s]
        rev[u][j] = mu
        for w in up[u]:
            rev[w][j] += mu
    H[s] = [0]*(r[-1]-r[s])
    for w in up[s]:
        coeff = rev[w]
        assert sum(coeff) == 0
        prefix, sign = 0, (-1)**(r[w]-r[s])
        for i, v in enumerate(coeff[:-1]):
            prefix += v
            for j, z in enumerate(H[w]):
                H[s][i+j] -= sign*prefix*z

sub = {q:p, t:p**4-(p-1)**4}
av,bv,cv = (int(z.subs(sub)) for z in (A,B,C))
assert H[0] == [av, 4*av+bv, 6*av+2*bv+cv, 4*av+bv, av]
print("q=3 m=1, rank populations:", [r.count(j) for j in range(6)])
print("direct H* ascending:", H[0], "gamma:", (av,bv,cv), "discriminant:", bv*bv-4*av*cv)
```
