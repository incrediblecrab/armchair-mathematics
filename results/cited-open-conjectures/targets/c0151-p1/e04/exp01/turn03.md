```python
from itertools import combinations
import sympy as S

A = S.Matrix([[int(4 <= (i-j) % 15 <= 11) for j in range(15)] for i in range(15)])
x = S.symbols("x")

def inspect(label, w, detail=False):
    n = sum(w)
    supp = [i for i in range(15) if w[i]]
    Q = A.extract(supp, supp) * S.diag(*(w[i] for i in supp))
    Q2 = Q*Q
    p, t3, t4 = Q2.trace(), (Q2*Q).trace(), (Q2*Q2).trace()
    inc = [w[i]*sum(A[i,j]*w[j] for j in supp) for i in range(15)]
    e = [sum(inc[(i+j)%15] for j in range(3)) for i in range(15)]
    f = [4*n*n*(4*n*n-6*p-6*z)+81*z*z for z in e]
    def clique(T):
        return all(A[i,j] == 1 for i,j in combinations(T,2))
    assert any(map(clique, combinations(supp,3)))
    assert not any(map(clique, combinations(supp,4)))
    P = Q.charpoly(x).as_poly()
    roots = P.intervals(eps=S.Rational(1,10**12))
    assert sum(m for _,m in roots) == len(supp)
    assert all(lo > 0 or hi <= 0 for (lo,hi),m in roots)
    pos = [(lo,hi,m) for (lo,hi),m in roots if lo > 0]
    rl,ru,_ = pos[-1]
    sp_lo = sum(m*lo**2 for lo,hi,m in pos)
    sp_hi = sum(m*hi**2 for lo,hi,m in pos)
    bound = S.Rational(4*n*n,9)
    def moment_margin(r):
        assert t4 > r**4
        return bound-p+max(0,r**3-t3)**2/(t4-r**4)
    def enclosure(a,b):
        return (int(S.floor(10**12*a/n**2)), int(S.ceiling(10**12*b/n**2)))
    print(label, "N,P,t3,t4:", (n,p,t3,t4), "min e,max F:", (min(e),max(f)),
          "cut passes:", sum(z >= 0 for z in map(int,f)))
    r0 = p/n
    print("  normalized margins x 10^12: mean-degree moment, true-rho moment, true spectral:",
          enclosure(moment_margin(r0),moment_margin(r0)),
          enclosure(moment_margin(rl),moment_margin(ru)), enclosure(bound-sp_hi,bound-sp_lo))
    if detail:
        print("  support characteristic polynomial:", S.factor(P.as_expr()))
        print("  positive isolating intervals (endpoints in millionths; multiplicity):",
              [(int(S.floor(lo*10**6)),int(S.ceiling(hi*10**6)),m) for lo,hi,m in pos])

w = (193,4,0,0,6,163,37,0,0,2,188,8,0,0,1)
inspect("first cut survivor", w, True)
for h in (2,10,100):
    inspect(f"filled survivor h={h}", tuple(h*v if v else 1 for v in w))
for a,b,c in [(4,1,0),(10,1,0),(100,1,0),(30,5,0),
              (100,10,1),(500,10,1),(500,20,1),(1000,30,1)]:
    inspect(f"period-five a,b,c={a,b,c}", (a,b,c,c,b)*3)
```
