```python
from fractions import Fraction as Q
from functools import cache
from itertools import permutations
from collections import Counter, defaultdict
from math import factorial, prod, lcm, gcd
import numpy as np
from scipy.optimize import milp, Bounds, LinearConstraint
import sympy as sp

n = 6

@cache
def parts(d, cap=6):
    if not d:
        return ((),)
    return tuple((i,)+p for i in range(min(d,cap),0,-1)
                 for p in parts(d-i,i))

@cache
def z(r):
    return prod(i**k*factorial(k) for i,k in Counter(r).items())

def mul(f,g):
    v = defaultdict(Q)
    for p,x in f.items():
        for q,y in g.items():
            v[tuple(sorted(p+q,reverse=True))] += x*y
    return {p:x for p,x in v.items() if x}

@cache
def complete(k):
    return {p:Q(1,z(p)) for p in parts(k)}

@cache
def schur(p):
    v = defaultdict(Q)
    for perm in permutations(range(len(p))):
        ks = [x-i+j for i,(x,j) in enumerate(zip(p,perm))]
        if min(ks, default=0)<0:
            continue
        sign = (-1)**sum(x>y for i,x in enumerate(perm) for y in perm[i+1:])
        u = {():Q(sign)}
        for k in ks:
            u = mul(u,complete(k))
        for r,c in u.items():
            v[r] += c
    return {r:c for r,c in v.items() if c}

@cache
def dim(p):
    return sum(c*n**len(r) for r,c in schur(p).items())

def norm(p):
    return {r:c/dim(p) for r,c in schur(p).items()}

def dom(p,q):
    return all(sum(p[:k])>=sum(q[:k]) for k in range(1,7))

gens = []
for k in range(1,7):
    for p in parts(k):
        gens.append((k,0,norm(p)))
        below = [q for q in parts(k) if p!=q and dom(p,q)]
        for q in below:
            if any(u!=q and dom(u,q) for u in below):
                continue
            g = {r:norm(p).get(r,0)-norm(q).get(r,0) for r in parts(k)}
            gens.append((k,1,{r:c for r,c in g.items() if c}))

ps = parts(6)
A = []
def visit(start,left,f,ndiff):
    if not left:
        col = [dim(p)*sum(c*z(r)*f.get(r,0) for r,c in schur(p).items()) for p in ps]
        assert sum(col) == int(not ndiff)
        A.append((ndiff,col))
        return
    for i in range(start,len(gens)):
        k,b,g = gens[i]
        if k>left:
            break
        visit(i,left-k,mul(f,g),ndiff+b)
visit(0,n,{():Q(1)},0)
assert len(A)==127
assert ps[4:6]==((3,3),(3,2,1))
print("basis:",ps)

# Search for a smaller integer h in the same four-dimensional subspace.
# h = c*(1,...,1,0) + w*1_{first 4} + v*1_{first 2} + u*1_{first 1}.
rows = []
for _,col in A:
    r = [sum(col[:-1]),sum(col[:4]),sum(col[:2]),col[0]]
    den = lcm(*(x.denominator for x in r))
    r = [int(x*den) for x in r]
    g = gcd(*r)
    if g:
        rows.append([x//g for x in r])
R = np.array(rows,dtype=float)
res = milp(c=np.ones(4),integrality=np.ones(4),
           bounds=Bounds([1,0,0,0],np.full(4,np.inf)),
           constraints=LinearConstraint(R,0,np.inf),
           options={"time_limit":20})
c,w,v,u = (825000,9625,18403,26677)
if res.x is not None:
    candidate = tuple(int(round(x)) for x in res.x)
    if candidate[0]>=1 and min(candidate)>=0 and all(
        sum(x*y for x,y in zip(row,candidate))>=0 for row in rows
    ):
        c,w,v,u = candidate
h = [c+w+v+u,c+w+v,c+w,c+w]+[c]*6+[0]
print("h on normalized Schurs:",h)
for k in range(4):
    margins = [sum(x*y for x,y in zip(h,col)) for b,col in A if b==k]
    assert min(margins)>=0
    print("difference factors, column count, zero count, least positive margin:",
          k,len(margins),margins.count(0),min((x for x in margins if x),default=None))

# On both target supports h is c except at 1^6. The coefficient of s_(1^6)
# equals specialization p_r -> (-1)^(r-1), i.e. evaluation at dimension -1
# in even degree. In the hook evaluation ratio, the hook denominators cancel.
t = sp.symbols('t')
def bottom(p):
    return sp.factor(prod((i*t-j)/((n+1-i)*t+j)
                          for i,width in enumerate(p,1) for j in range(width)))
bs = [sp.factor(c*(1-bottom(p))) for p in ((3,3),(3,2,1))]
F = sp.factor(bs[0]-bs[1])
print("h.D(t) =",F,"slope =",sp.diff(F,t).subs(t,1))
T = sp.Rational(3,2)
print("tau = 3/2; separate pairings =",[B.subs(t,T) for B in bs],
      "difference =", F.subs(t,T))
assert F.subs(t,T)<0
# Cross-check the hook specialization against direct (2.8)-(2.10).
X = sp.Matrix([[schur(p).get(r,0) for r in ps] for p in ps])
G = X*sp.diag(*(z(r)/T**len(r) for r in ps))*X.T
for p,B in zip(((3,3),(3,2,1)),bs):
    i = ps.index(p)
    J = [j for j,q in enumerate(ps) if p!=q and dom(p,q)]
    a = dict(zip(J,G.extract(J,J).inv()*(-G.extract(J,[i]))))
    a[i] = 1
    assert sum(x*dim(ps[j])*h[j] for j,x in a.items())/sum(
        x*dim(ps[j]) for j,x in a.items()) == B.subs(t,T)
```
