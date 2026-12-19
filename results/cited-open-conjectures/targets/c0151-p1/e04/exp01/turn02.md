```python
import itertools
from functools import reduce
from math import gcd
import sympy as S

A = S.Matrix(15, 15, lambda i,j: int(4 <= (i-j) % 15 <= 11))
x = S.symbols("x")

def inspect(label, w):
    n = sum(w)
    supp = [i for i in range(15) if w[i]]
    Q = A.extract(supp, supp) * S.diag(*(w[i] for i in supp))
    p = (Q**2).trace()
    t3, t4 = (Q**3).trace(), (Q**4).trace()
    incidence = [w[i]*sum(A[i,j]*w[j] for j in supp) for i in range(15)]
    e = [sum(incidence[(i+j)%15] for j in range(3)) for i in range(15)]
    f = [4*n*n*(4*n*n-6*p-6*z)+81*z*z for z in e]
    omega = max(len(T) for k in range(1,5) for T in itertools.combinations(supp,k)
                if all(A[i,j] for i,j in itertools.combinations(T,2)))
    assert omega == 3
    P = Q.charpoly(x).as_poly()
    roots = P.intervals(eps=S.Rational(1,10**11))
    pos = [(lo,hi,m) for (lo,hi),m in roots if lo > 0]
    assert all(lo > 0 or hi <= 0 for (lo,hi),m in roots)
    rl,ru,_ = pos[-1]
    sp_lo = sum(m*lo**2 for lo,hi,m in pos)
    sp_hi = sum(m*hi**2 for lo,hi,m in pos)
    bound = S.Rational(4*n*n,9)
    def moment_margin(r):
        assert t4 > r**4
        return bound-p+max(0,r**3-t3)**2/(t4-r**4)
    def enclosure(a,b):
        return (int(S.floor(10**9*a/n**2)), int(S.ceiling(10**9*b/n**2)))
    print(label, "n,p,t3,t4:", (n,p,t3,t4), "min e, max F:", (min(e),max(f)),
          "cut passes:", sum(int(bool(z >= 0)) for z in f))
    print("  1e9 times normalized moment margin at mean degree, then true rho:",
          enclosure(moment_margin(p/n), moment_margin(p/n)),
          enclosure(moment_margin(rl), moment_margin(ru)),
          "; 1e9 times normalized true 4n²/9-s+:", enclosure(bound-sp_hi,bound-sp_lo))
    if label == "first cut survivor":
        print("  support characteristic polynomial:", S.factor(P.as_expr()))
        print("  positive root enclosures (floor,ceil in millionths; multiplicity):",
              [(int(S.floor(lo*10**6)),int(S.ceiling(hi*10**6)),m) for lo,hi,m in pos])

w = (193,4,0,0,6,163,37,0,0,2,188,8,0,0,1)
inspect("first cut survivor", w)
for h in (2,10,100):
    inspect(f"filled survivor h={h}", tuple(h*v if v else 1 for v in w))
for a,b,c in [(4,1,0),(10,1,0),(100,1,0),(30,5,0),
              (100,10,1),(500,10,1),(500,20,1),(1000,30,1)]:
    inspect(f"period-five a,b,c={a,b,c}", (a,b,c,c,b)*3)
```
