```python
import sympy as S
from math import isqrt
from itertools import combinations
from collections import Counter

# At the preserved root x, (x-k)(x-1)=p=k-s. For fixed k,s
# completing either defect only increases Q, by positive semidefinite updates.
x, t, d, y = S.symbols("x t d y", real=True)
p = x-1-(x-2)*d
k = x-p/(x-1)
s = k-p
r = (p-1)/(x-2)
for parity in (-1, 1):
    # Maximal private defect: a=b=p. Eliminate the degree-two leaves.
    H = k-x+r+(1+parity)*s/(x-2)
    C = p+1-x+parity+r
    B = 1+parity*r
    M = S.Matrix([[H,B],[B,C]]).applyfunc(S.factor)
    print("private parity",parity,"Schur",M.tolist(),"det",S.factor(M.det()))
    if parity == 1:
        target = -4+(8+2/(x-1))*d-2*x*d**2
        assert S.factor(M.det()-target) == 0
        print("even det upper bound for x>=3:",
              -4+S.Rational(9**2,8*3))

# Maximal shared defect: t=s-1. In the even block the hub
# coordinate is normalized by sqrt(2); the odd block has the known root.
r = t/(x-3)
M = S.Matrix([[2*r,S.sqrt(2)*(1+r)],
              [S.sqrt(2)*(1+r),t+2-x+r]])
print("shared even det / 2:",S.factor(M.det()/2))
assert S.factor(M.det()/2-(t*(t-x)/(x-3)-1)) == 0

# Polynomials checking the uniform edge-sum inequalities at k=5+y:
# shared old-old gain, small-defect mixed gain, large-defect clique gain.
K = 5+y
for poly in (K**2-1-4*K, 4*(K-1)**2-5*(K+2),
             K*(K-1)-2*(2*K-1)):
    print("R certificate polynomial:",S.expand(poly))
    assert all(c>0 for c in S.Poly(poly,y).all_coeffs())

# Cover all exceptional small k directly, with a 2/5 gap certificate
# against the actual Q2, not just against the preserved eigenvalue.
T = 1<<32
def small(k,s,t,a,b):
    p=k-s
    V=2+s+2*p
    shared=list(range(2,2+s))
    L=list(range(2+s,2+s+p))
    U=list(range(2+s+p,V))
    E=[(0,v) for v in shared+L]+[(1,v) for v in shared+U]
    if t:
        E += [(shared[0],v) for v in shared[1:t+1]]
    if a:
        E += [(L[0],v) for v in U[:a]]+[(U[0],v) for v in L[1:b]]
    adj=[[] for _ in range(V)]
    for i,j in E:
        adj[i].append(j)
        adj[j].append(i)
    D=list(map(len,adj))
    terms=Counter((D[i]+D[j]-2)*(D[i]+D[h]-2)
                  for i,nb in enumerate(adj) for j,h in combinations(nb,2))
    Rlo=S.Rational(sum(m*isqrt(T*T//v) for v,m in terms.items()),T)
    Q=S.diag(*D)
    for i,j in E:
        Q[i,j]=Q[j,i]=1
    P=S.Poly(Q.charpoly().as_expr())
    signs=[S.sign(c) for c in P.shift(1+Rlo-S.Rational(2,5)).all_coeffs() if c]
    assert sum(i!=j for i,j in zip(signs,signs[1:]))<=1

counts=Counter()
for K in range(1,5):
    for S0 in range(K+1):
        for t0 in range(1,S0):
            small(K,S0,t0,0,0)
            counts["shared"]+=1
        for a in range(1,K-S0+1):
            for b in range(1,a+1):
                small(K,S0,0,a,b)
                counts["private"]+=1
print("small-k actual gap >= 2/5:",dict(counts))

# Exact near-equality trends. Parameter u=1/sqrt(k).
u=S.symbols("u",positive=True)
K=1/u**2
Gprivate=S.sqrt(2/K)+2*(S.sqrt(1-1/K)-1)
Rshared=((K-2)*(K-3)/(K-1)+4*(K-2)/S.sqrt((K-1)*(K+1))
         +4/(K+1)+2/S.sqrt(K+1))
theta=(K-1+S.sqrt((K+1)**2-8))/2
print("limits of sqrt(k)*gap, single private / shared edge:",
      S.limit(Gprivate/u,u,0,dir="+"),S.limit((Rshared-theta)/u,u,0,dir="+"))
```
