```python
from math import comb
from functools import cache
import sympy as s

@cache
def euler(j):
    if j <= 1:
        return (1,)
    p = euler(j-1)
    return tuple((i+1)*(p[i] if i < len(p) else 0)
                 + (j-i)*(p[i-1] if i else 0) for i in range(j))

def uniform(r, n, choose=comb):
    h = [choose(n-1, r-1)] + [0]*(r-1)
    for j in range(r-1):
        w = choose(n, j)*choose(n-j-1, r-j-1)
        for i, a in enumerate(euler(j)):
            for k in range(1, r-j):
                h[i+k] += w*a
    return h

def gamma(h):
    d = len(h)-1
    g = []
    for i in range(d//2+1):
        g.append(h[i]-sum(a*comb(d-2*j, i-j) for j,a in enumerate(g)))
    return g

n, q, z, u = s.symbols('n q z u')
def symbolic_binom(v, k):
    return s.prod(v-i for i in range(k))/s.factorial(k)

g = [s.factor(a) for a in gamma(uniform(6, n, symbolic_binom))]
print("rank 6 uniform gamma:", g)
disc = lambda v: v[1]**2-4*v[0]*v[2]
G = [s.expand(a.subs(n,q*q)-(q**5-u)*a.subs(n,q)) for a in g]
D = s.Poly(disc(G), u)
print("u=q^5-m; Delta coefficients in increasing powers of u:")
for i in range(3):
    f = D.nth(i)
    p = s.Poly(f.subs(q,z+7),z)
    print(i, "factor:", s.factor(f), "shifted min coefficient:",min(p.all_coeffs()))

cnt = interior = 0
for q0 in s.primerange(7, 10001):
    Q = q0**5
    a = gamma(uniform(6, q0*q0))
    b = gamma(uniform(6, q0))
    def row(m):
        v = [i-m*j for i,j in zip(a,b)]
        return (disc(v),m,*v)
    c2 = disc(b)
    c1 = row(1)[0]-disc(a)-c2
    cand = {1,Q}
    if c2 > 0:
        k = (-c1)//(2*c2)
        cand.update(m for m in (k,k+1) if 1 <= m <= Q)
    d,m,A,B,C = min(row(m) for m in cand)
    interior += 1 < m < Q
    cnt += 1
    if q0 <= 13 or d <= 0:
        print("min (q,m,A,B,C,Delta):", (q0,m,A,B,C,d))
    if d < 0:
        break
print("primes checked:",cnt,"interior minima:",interior)
```
