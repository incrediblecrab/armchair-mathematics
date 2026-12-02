```python
from functools import cache
from math import prod
import sympy as sp

q = sp.symbols("q")
P = lambda x: sp.Poly(x, q, domain=sp.ZZ)
one, zero, Q = P(1), P(0), P(q)

@cache
def G(n, k):
    if k < 0 or k > n:
        return zero
    if k == 0:
        return one
    return G(n-1, k-1) + Q**k * G(n-1, k)

def gamma(t):
    N = {j: G(6,j) - t*G(5,j-1) + (t-1)*G(4,j-2) for j in range(1,6)}
    beta = [one]
    for mask in range(1,32):
        J = [6-i for i in range(1,6) if mask & (1 << (i-1))]
        beta.append(N[J[0]] * prod(G(a,b) for a,b in zip(J,J[1:])))
    for bit in (1,2,4,8,16):
        for mask in range(32):
            if mask & bit:
                beta[mask] -= beta[mask ^ bit]
    return [sum((beta[31 ^ S] for S in range(16)
                 if not (S & (S << 1)) and S.bit_count() == k), zero)
            for k in range(3)]

A = gamma(0)
B = [v-u for u,v in zip(A,gamma(1))]
C = [a+(Q-1)*b for a,b in zip(A,B)]  # t=q-1
for i in range(3):
    print(f"gamma_{i}: t=0:",sp.factor(A[i].as_expr()),
          " slope in t:",sp.factor(B[i].as_expr()))

def disc(v):
    return v[1]**2 - 4*v[0]*v[2]

def cross(u,v):
    return u[1]*v[1] - 2*(u[0]*v[2] + u[2]*v[0])

# For s=q-1-t the discriminant is d0+d1*s+d2*s^2.
d0,d1,d2 = disc(C), -2*cross(C,B), disc(B)
def summary(f):
    shifted = f.shift(2)
    return (f.degree(), min(shifted.all_coeffs()), f.eval(2),
            f.terms()[-1][0][0] if not f.is_zero else None)
print("certificates: (degree, min coefficient in q-2, value at 2, valuation in q)")
for name,f in [("d0",d0),("d1",d1),("d2",d2),
               ("endpoint0",disc(A)),("mixed Bernstein coefficient",cross(A,C))]:
    print(name,summary(f))
for v in (2,3,4,5,7,8,9,16,31,64,127,1024):
    a,b,c = (int(p.eval(v)) for p in (d2,d1,d0))
    candidates = {0,v-1}
    if a > 0:
        s0 = -b//(2*a)
        candidates.update(s for s in (s0,s0+1) if 0 <= s < v)
    delta,s = min((a*s*s+b*s+c,s) for s in candidates)
    t = v-1-s
    g = [int(p.eval(v)+t*h.eval(v)) for p,h in zip(A,B)]
    print("q,t_min,gamma,Delta_min:",v,t,g,delta)
```
