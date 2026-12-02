```python
from math import comb, prod
from functools import cache
from sympy.polys.rings import ring
from sympy.polys.domains import ZZ

# Expand symbolically, independently of the sampled finite differences.
R, u, v, t = ring("u,v,t", ZZ)
q = 2 + u
C = q + v
Q = q**6 + t

def mul(xs):
    return prod(xs, start=R.one)

@cache
def gaussian(n, k):
    if k == 0 or k == n:
        return R.one
    return gaussian(n-1, k-1) + q**k * gaussian(n-1, k)

def Dtail(m):
    return mul(q**a - 1 for a in range(m+1, 6))

L = q**10 * Dtail(0)
scale = L * C**5
A = [Q-q**a for a in range(5)]
B = [Q-C*q**a for a in range(5)]
flags = [scale]
for J in range(1, 32):
    ranks = [r for r in range(1, 6) if J & (1 << (r-1))]
    s, m = ranks[0], ranks[-1]
    multinomial = mul(gaussian(b, b-a) for a,b in zip([0]+ranks, ranks))
    cleared = q**(10-comb(m,2)) * Dtail(m) * multinomial
    flags.append(cleared * C**(5-s) * (C**s*mul(A[:s])-mul(B[:s])) * mul(A[s:m]))

beta = flags[:]
for i in range(5):
    for J in range(32):
        if J & (1 << i):
            beta[J] = beta[J] - beta[J ^ (1 << i)]

g = [R.zero for _ in range(3)]
for S in range(16):
    if not (S & (S << 1)):
        g[S.bit_count()] += beta[31 ^ S]

delta = g[1]**2 - 4*g[0]*g[2]
print("ordinary monomials (q-2)^h (C-q)^j (Q-q^6)^i; no interpolation")
print("i, number of nonzero coefficients, number negative, minimum nonzero coefficient")
for i in range(11):
    vals = [a for (h,j,k),a in delta.items() if k == i]
    print(i, len(vals), sum(a < 0 for a in vals), min(vals))
print("total nonzero, degrees (h,j,i), constant:", len(delta),
      tuple(max(e[d] for e in delta) for d in range(3)), delta.get((0,0,0),0))

def at(p, u0, v0, t0):
    return int(sum(a*u0**h*v0**j*t0**i for (h,j,i),a in p.items()))

for q0,n,k in [(2,6,3),(2,7,3),(3,6,2)]:
    point = (q0-2, q0**(n-k)-q0, q0**n-q0**6)
    d = at(scale,*point)
    vals = [at(p,*point) for p in g]
    assert all(a%d == 0 for a in vals)
    a,b,c = [z//d for z in vals]
    assert at(delta,*point) == d*d*(b*b-4*a*c)
    print("(q,n,k), gamma, Delta:",(q0,n,k),(a,b,c),b*b-4*a*c)
```
