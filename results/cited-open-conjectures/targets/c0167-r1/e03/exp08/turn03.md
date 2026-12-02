```python
from collections import Counter
from itertools import combinations
from math import isqrt
import sympy as S

X = S.Symbol("X")
T = 1 << 32

def small(k, s, t, a, b):
    p = k-s
    n = 2+s+2*p
    shared = list(range(2, 2+s))
    L = list(range(2+s, 2+s+p))
    U = list(range(2+s+p, n))
    E = [(0,v) for v in shared+L] + [(1,v) for v in shared+U]
    if t:
        E += [(shared[0],v) for v in shared[1:t+1]]
    if a:
        E += [(L[0],v) for v in U[:a]] + [(U[0],v) for v in L[1:b]]
    adj = [[] for _ in range(n)]
    for i,j in E:
        adj[i].append(j)
        adj[j].append(i)
    deg = list(map(len,adj))
    terms = Counter((deg[i]+deg[j]-2)*(deg[i]+deg[h]-2)
                    for i,nb in enumerate(adj) for j,h in combinations(nb,2))
    Rlo = S.Rational(sum(m*isqrt(T*T//v) for v,m in terms.items()), T)
    Q = S.diag(*deg)
    for i,j in E:
        Q[i,j] = Q[j,i] = 1
    P = S.Poly(Q.charpoly(X).as_expr(), X, domain=S.QQ)
    def variations(coeffs):
        v = [S.sign(c) for c in coeffs if c != 0]
        assert all(c in (-1,1) for c in v)
        return sum(a != b for a,b in zip(v,v[1:]))
    assert variations(P.shift(1+Rlo-S.Rational(2,5)).all_coeffs()) <= 1

    # Count roots strictly above z using exact signs of the Taylor coefficients.
    disc = (k+1)**2-4*s
    z = (k+1+S.sqrt(disc))/2
    coeffs = []
    while not P.is_zero:
        coeffs.append(S.expand(P.as_expr().subs(X,z)))
        P = P.diff()
    assert coeffs[0] == 0 and variations(coeffs[::-1]) == 1

counts = Counter()
for k in range(1,5):
    for s in range(k+1):
        p = k-s
        for t in range(max(1,s)):
            for a,b in [(0,0)]+[(a,b) for a in range(1,p+1) for b in range(1,a+1)]:
                if t or a:
                    small(k,s,t,a,b)
                    counts["joint" if t and a else "shared" if t else "private"] += 1
print("k <= 4: actual Q2=z and R-(Q2-1)>=2/5", dict(counts))

# Common upper envelope: complete BOTH defects, so checking at most one
# positive eigenvalue of Q-zI there also controls either defect separately.
x,d,t = S.symbols("x d t")
p = x-1-(x-2)*d
k = x-p/(x-1)
s = S.factor(k-p)
r = (p-1)/(x-2)
u = t/(x-3)
C = S.factor(p+2-x+r)   # private center diagonal, even block
D = S.factor(t+2-x+u)   # shared center diagonal, even block
assert S.factor(C-(2-s*(x-1)**2/(x*(x-2)))) == 0
assert S.factor(D-(x-2)*(t-x+3)/(x-3)) == 0
print("joint, s>=2 and p>=2: deleting even hub leaves diagonal C,D =",
      "2-s*(1+1/(x*(x-2)))", "and", D, "with t=s-1")

# p=1: the only private edge changes the even private-leaf pole from 1 to 3.
# The odd mode is unchanged. Check the even 2-by-2 determinant directly.
increment = 1/(x-3)-1/(x-1)
H = 2*u+increment
M = S.Matrix([[H,S.sqrt(2)*(1+u)], [S.sqrt(2)*(1+u),D]])
target = t*(t-x)/(x-3)-1+D/((x-3)*(x-1))
assert S.factor(M.det()/2-target) == 0
print("p=1 joint even determinant / 2 =", target)

# R compensation at an old line vertex: old degree h, added incidence r,
# old incident R-weight at most sqrt(h/(k-1)). Use A=sqrt(h+r), B=sqrt(h).
A,B = S.symbols("A B", positive=True)
assert S.factor((1-B/A)/(A**2-B**2)-1/(A*(A+B))) == 0
print("per incidence: loss <= B/(sqrt(k-1)*A*(A+B));",
      "gain >= 1/(2*sqrt(k-1)*A) whenever new line degree <= 4*(k-1)")

u = S.symbols("u",positive=True)
K = 1/u**2
Gp = S.sqrt(2/K)+2*(S.sqrt(1-1/K)-1)
Rs = ((K-2)*(K-3)/(K-1)+4*(K-2)/S.sqrt((K-1)*(K+1))
      +4/(K+1)+2/S.sqrt(K+1))
theta = (K-1+S.sqrt((K+1)**2-8))/2
print("limits of sqrt(k)*actual gap, one private edge at s=0 / one shared edge at s=2:",
      S.limit(Gp/u,u,0,dir="+"), S.limit((Rs-theta)/u,u,0,dir="+"))
```
