```python
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, product
from collections import Counter
import sympy as sp

# On a complete four-partite graph, no vertex has pattern 00 around an edge.
# On the remaining patterns (01,10,11), every allowed kernel is
# a*u*u' + b*v*v', u=(1,-1,0), v=(1,1,-1), a=3/2-2b, 0<=b<=3/4.
def profile(w):
    n = sum(w)
    pairs = list(combinations(range(4), 2))
    m = sum(w[i]*w[j] for i,j in pairs)
    U = [[0]*4 for _ in w]
    V = [[0]*4 for _ in w]
    for i,j in pairs:
        u = [int(x==i)-int(x==j) for x in range(4)]
        v = [1 if x in (i,j) else -1 for x in range(4)]
        for x,y in product(range(4), repeat=2):
            U[x][y] += w[i]*w[j]*u[x]*u[y]
            V[x][y] += w[i]*w[j]*v[x]*v[y]
    # Polynomial c + l*b + h*b^2 = ||A+Y||_F^2 - 9*n^2/16.
    c = l = h = 0
    for x,y in product(range(4), repeat=2):
        p = 2*m*(x!=y) + 3*U[x][y]
        q = 2*V[x][y] - 4*U[x][y]
        t = w[x]*w[y]
        c += t*p*p
        l += 2*t*p*q
        h += t*q*q
    c = F(c,4*m*m) - F(9*n*n,16)
    l,h = F(l,4*m*m), F(h,4*m*m)
    opt = min(F(3,4),max(F(0),-l/(2*h))) if h else (F(0) if l>=0 else F(3,4))
    return (c,l,h),opt,c+l*opt+h*opt**2

counts = Counter()
first = None
for w in combinations_with_replacement(range(1,26),4):
    n = sum(w)
    if n>28:
        continue
    m = (n*n-sum(t*t for t in w))//2
    if 32*m < 9*n*n:
        continue
    poly,b,gap = profile(w)
    counts["tested"] += 1
    counts["strict_obstruction" if gap>0 else "attainable"] += 1
    if gap>0 and (first is None or (n,w)<first[:2]):
        first = n,w,poly,b,gap
print("Exact counts for sorted four-part sizes, n<=28:",dict(counts))
print("Equal-pair family (1,1,k,k):")
for k in range(1,15):
    w = (1,1,k,k)
    delta = F(sum(w)**2-sum(t*t for t in w),sum(w)**2)
    if delta >= F(9,16):
        _,b,gap = profile(w)
        print(k,"delta",delta,"best b",b,"minimum squared-norm excess",gap)
if first:
    n,w,poly,b,gap = first
    print("Smallest strict obstruction:",w,"n",n,"excess polynomial [1,b,b^2]",poly,
          "minimum at",b,"exact minimum excess",gap)
    color = [i for i,t in enumerate(w) for _ in range(t)]
    A = sp.Matrix(n,n,lambda x,y: int(color[x]!=color[y]))
    edges = [(i,j) for i,j in combinations(range(n),2) if A[i,j]]
    m = len(edges)
    roots = list(range(n))
    omega = max(k for k in range(1,n+1) if any(all(A[x,y] for x,y in combinations(t,2))
                                                    for t in combinations(roots,k)))
    print("Edges",edges,"m",m,"density",F(2*m,n*n),"omega",omega)
    z = sp.symbols("b", real=True)
    u,v = sp.Matrix([0,1,-1,0]),sp.Matrix([0,1,1,-1])
    K = (sp.Rational(3,2)-2*z)*u*u.T + z*v*v.T
    Y = sp.zeros(n)
    for i,j in edges:
        p = [2*A[i,x]+A[j,x] for x in roots]
        assert 0 not in p
        Y += K.extract(p,p)
    Y /= m
    excess = sp.expand(sum(t*t for t in A+Y)-sp.Rational(9*n*n,16))
    assert excess == sum(sp.Rational(t)*z**i for i,t in enumerate(poly))
    print("Direct full adjacency witness excess:",sp.factor(excess),
          "vertex of quadratic",sp.solve(sp.diff(excess,z),z))
    print("Adjacency characteristic polynomial:",sp.factor(A.charpoly().as_expr()))
    splus = sp.simplify(sum(ev**2*mult for ev,mult in A.eigenvals().items() if ev.is_positive))
    D = sp.simplify(sp.Rational(n*n*(omega-1)**2,omega**2)-splus)
    print("Actual s+:",splus,"paper's squared slack:",D,"strictly positive:",D.is_positive)
    # Independent six-draw expansion at the optimal kernel, including repeats.
    K = K.subs(z,sp.Rational(b))
    den = int(sp.ilcm(*(t.q for t in K)))
    ki = [[int(den*K[i,j]) for j in range(4)] for i in range(4)]
    aa = [[int(A[i,j]) for j in roots] for i in roots]
    accum = 0
    for i,j,k,l,x,y in product(roots, repeat=6):
        if not (aa[i][j] and aa[k][l]):
            continue
        def term(a,b):
            return den*aa[x][y] + ki[2*aa[a][x]+aa[b][x]][2*aa[a][y]+aa[b][y]]
        accum += 9*den**2-16*term(i,j)*term(k,l)
    flag_value = F(accum,16*den**2*n**6)
    assert flag_value == -F(2*m,n*n)**2*gap/n**2 < 0
    print("Exact six-draw target at the BEST admissible kernel:",flag_value)
```
