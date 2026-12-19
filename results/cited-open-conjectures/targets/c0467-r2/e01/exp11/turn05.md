```python
from functools import cache
from collections import Counter
from math import comb, factorial, gcd, prod
import sympy as S

# Short all-parameter certificate: prove positivity on the entire real ray
# x >= 6d, then give individual nonintegrality witnesses below that ray.
T = [(6,), (3,3), (4,2), (5,1), (2,2,2), (3,2,1), (4,1,1),
     (2,2,1,1), (3,1,1,1), (2,1,1,1,1), (1,)*6]

@cache
def mark(mu, lam):
    if not mu:
        return int(not any(lam))
    return sum(mark(mu[1:], lam[:i]+(s-mu[0],)+lam[i+1:])
               for i,s in enumerate(lam) if s>=mu[0])

Y = S.Matrix([[mark(mu,lam) for lam in T] for mu in T])
sizes = [720//prod(i**k*factorial(k) for i,k in Counter(mu).items())
         for mu in T]
sgn = S.Matrix([[s*(-1)**(6-len(mu)) for s,mu in zip(sizes,T)]])/720
for d in (1,2,3,6):
    c = [(comb(2*len(mu)-2,len(mu)-1)-mu.count(1))*gcd(*mu)*gcd(gcd(*mu),d)
         for mu in T]
    def trace(x):
        return S.Matrix([v*x**(len(mu)-1) for v,mu in zip(c,T)])
    # Column k is 360 times [y^k] of the orbit vector at x = 6d+y.
    B = S.Matrix([[v*comb(len(mu)-1,k)*(6*d)**(len(mu)-1-k)
                   if k<len(mu) else 0 for k in range(6)]
                  for v,mu in zip(c,T)])
    W = 360*Y.inv()*B
    assert all(v.is_Integer and v>=0 for v in W)
    print("d",d,"shifted coefficient minima (excluding forced high-degree zeros):",
          [min(W[i,k] for i,mu in enumerate(T) if len(mu)>k) for k in range(6)])
    for x in range(d*d,6*d,d*d):
        v = trace(x)
        sign_mult = (sgn*v)[0]
        u = Y.inv()*v
        assert u[-1] == sign_mult
        assert any(z.q != 1 for z in u)
        print("small case d,x:",d,x,"sign multiplicity:",sign_mult,
              "first nonintegral Young coordinate:",
              next((T[i],z) for i,z in enumerate(u) if z.q!=1))
```
