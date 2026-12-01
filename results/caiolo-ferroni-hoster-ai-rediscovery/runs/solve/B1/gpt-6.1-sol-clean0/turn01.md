```python
from functools import lru_cache
from math import comb
import sympy as sp

x = sp.Symbol("x")

def dual_projective(q, N):
    @lru_cache(None)
    def gb(d, a):
        if not 0 <= a <= d:
            return 0
        z = 1
        for i in range(a):
            z = z * (q**(d-i)-1) // (q**(i+1)-1)
        return z

    @lru_cache(None)
    def alpha(d, n, S):
        if not S:
            return 1
        s, T = S[-1], S[:-1]
        return sum(gb(d,a)*comb(n,s-a)*alpha(a,s-a,T)
                   for a in range(max(0,s-n), min(d,s)+1))

    masks = range(64)
    A = {}
    c = q**6 * comb(N,4)
    for m in masks:
        S = tuple(i+1 for i in range(6) if m >> i & 1)
        A[m] = alpha(6,N,S)
        if m & 32:
            T = S[:-1]
            A[m] += c*(alpha(3,4,T)-alpha(3,4,S))
    B = {}
    for m in masks:
        s = m
        total = 0
        while True:
            total += (-1)**((m.bit_count()-s.bit_count())) * A[s]
            if s == 0:
                break
            s = (s-1)&m
        B[m] = total
    g = [0]*4
    for m in range(32):
        if not (m & (m << 1)):
            g[m.bit_count()] += B[63 ^ m]
    P = sp.Poly(sum(g[i]*x**i*(1+x)**(6-2*i) for i in range(4)),x)
    D = sp.discriminant(sum(g[i]*x**i for i in range(4)),x)
    h = list(reversed(P.all_coeffs()))
    defects = [h[i]**2-h[i-1]*h[i+1] for i in range(1,6)]
    return g, P, D, defects

for q in [2,3,4,5,8,16,32,128,512]:
    g,P,D,defects = dual_projective(q,q**3)
    print("q =",q, "gamma signs =",[sp.sign(v) for v in g],
          "disc sign =",sp.sign(D), "LC signs =",[sp.sign(v) for v in defects])
    if D < 0:
        print("COUNTEREXAMPLE:",P.as_expr())
        print("gamma =",g)
        print("discriminant =",D)
        break
```

