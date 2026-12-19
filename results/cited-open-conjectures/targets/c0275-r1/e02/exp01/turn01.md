```python
from itertools import combinations
from math import prod
from collections import Counter
import sympy as sp
from sympy.polys.rings import ring

# Coordinates (x,y,t); coordinate 0 is infinity. In the slice t=1 the
# lines are x=0, x=2, y=0, x+y=1. The proper cyclic flat is {1,2}.
forms = [(0,0,1), (1,0,0), (1,0,-2), (0,1,0), (1,1,-1)]
I = (1,2,3,4)
def cross(a,b):
    return (a[1]*b[2]-a[2]*b[1], a[2]*b[0]-a[0]*b[2],
            a[0]*b[1]-a[1]*b[0])
def sgn(x): return (x>0)-(x<0)
def compose(x,y): return tuple(a or b for a,b in zip(x,y))
def le(x,y): return all(a==0 or a==b for a,b in zip(x,y))
def at(x,k): return tuple(x[i] for i in k)

coc = set()
for a,b in combinations(forms,2):
    v = cross(a,b)
    if any(v):
        s = tuple(sgn(sum(x*y for x,y in zip(v,f))) for f in forms)
        coc.update((s,tuple(-u for u in s)))
L = {(0,)*5}
todo = list(L)
while todo:
    s = todo.pop()
    for c in coc:
        z = compose(s,c)
        if z not in L:
            L.add(z)
            todo.append(z)

def classify(covs):
    top = sorted(p for p in covs if p[0]==1 and 0 not in p)
    inf = [d for d in covs if d[0]==0]
    D = {}
    for p in top:
        m = (0,)*len(p)
        for d in inf:
            if le(d,p): m = compose(m,d)
        assert m in covs and le(m,p)
        D[p] = m
    return top, [p for p in top if any(D[p])], D

F,U,D = classify(L)
B = sorted(set(F)-set(U))
inf = [x for x in L if x[0]==0]
flats = sorted({tuple(i for i in I if x[i]==0) for x in inf},
               key=lambda k:(len(k),k))

R,b1,b2,b3,b4 = ring("b1,b2,b3,b4",sp.ZZ)
b = (None,b1,b2,b3,b4)
def gramdet(signs,coords):
    # Subset DP: exact determinant in Z[b1,b2,b3,b4], no specialization.
    n = len(signs)
    G = [[prod((b[i] for i,x,y in zip(coords,p,q) if x!=y),start=R.one)
          for q in signs] for p in signs]
    det = {0:R.one}
    for mask in range(1,1<<n):
        row = mask.bit_count()-1
        val = R.zero
        for j in range(n):
            if mask>>j & 1:
                term = det[mask^(1<<j)] * G[row][j]
                val += -term if (mask>>(j+1)).bit_count()%2 else term
        det[mask] = val
    return det[(1<<n)-1]

VU = gramdet([at(p,I) for p in U],I)
V = gramdet([at(p,I) for p in F],I)
lhs,rhs = VU,R.one
print("feasible, unbounded, bounded:",len(F),len(U),len(B))
for K in flats:
    if K==I: continue
    rest = tuple(i for i in I if i not in K)
    CK = sorted({at(d,rest) for d in inf if all(d[i]==0 for i in K)
                 and all(d[i]!=0 for i in rest)})
    local = {at(p,(0,)+K) for p in L}
    lk,uk,_ = classify(local)
    bk = set(lk)-set(uk)
    stratum = [p for p in U if tuple(i for i in I if D[p][i]==0)==K]
    pairs = {(at(p,rest),at(p,(0,)+K)) for p in stratum}
    assert pairs == {(d,v) for d in CK for v in bk}
    assert len(pairs)==len(stratum)
    dc = gramdet(CK,rest)
    du = gramdet([p[1:] for p in uk],K)
    dv = gramdet([p[1:] for p in lk],K)
    lhs *= du**len(CK)
    rhs *= dc**len(bk)*dv**len(CK)
    print("K, central topes, local bounded, stratum size:",
          K,len(CK),len(bk),len(stratum))
assert lhs==rhs

def f(*idx): return R.one-prod((b[i] for i in idx),start=R.one)**2
assert VU == f(1)**2*f(2)**2*f(3)**2*f(4)**2*f(1,2,3,4)*f(3,4)
assert V == f(1)**3*f(2)**3*f(3)**4*f(4)**4
print("Exact block product: PASS")
print("with f_J=1-b_J^2, det V_U = f1^2 f2^2 f3^2 f4^2 f1234 f34")
print("det V = f1^3 f2^3 f3^4 f4^4")

# Independent check of (2) from the common feasible faces themselves.
q = sp.symbols("q")
def Sentry(p,u):
    ds = sum(x!=y for x,y in zip(p,u))
    faces = [g for g in L if g[0]==1 and le(g,p) and le(g,u)]
    return sp.expand((-q)**ds * sum((q*q-1)**(2-g.count(0)) for g in faces))
S = sp.Matrix([[Sentry(p,u) for u in B] for p in B])
print("S =",S)
detS = sp.factor(S.det())
assert sp.expand(detS-(1+q*q)*(1+q*q+q**4+q**6))==0
print("det S =",detS)
```
