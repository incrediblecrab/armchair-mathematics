```python
from itertools import product
from math import comb
from functools import cache
from collections import Counter
import sympy as sp

# Sharpness control for the same exclusion: a 36-point residual with tail 5.
# Work over Q, then take its algebraic closure. Homogeneous coordinates [t:x:y:z:w].
grid = list(product(range(3), repeat=4))
Y = [p for p in grid if p[0]<2 and p[1]<2]
Z = [p for p in grid if p not in Y]
def exps(d):
    return [p for p in product(range(d+1), repeat=4) if sum(p)<=d]
def evalmat(pts,d):
    from math import prod
    return sp.Matrix([[prod(x**k for x,k in zip(p,m)) for m in exps(d)] for p in pts])
def W(p):
    t,x,y,z,w = (1,)+p
    q = (x-2*t)*(y-2*t)
    return [v*(v-t)*(v-2*t) for v in p] + [q*v for v in (t,x,y,z,w)]
assert [p for p in grid if not any(W(p))]==Z
# First four equations cut out precisely the grid, with no points at t=0.
print("Sharp control: |Y|, h_Y(4), g_Y(4), |Z|, h_Z(3), dim I_Z(3):",
      len(Y), (h:=evalmat(Y,4).rank()), len(Y)-h, len(Z),
      (r:=evalmat(Z,3).rank()), comb(7,3)-r)
# The first four forms evaluate to zero on the grid, so certify their
# independence together with the other five from polynomial coefficients.
t,x,y,z,w = sp.symbols("t x y z w")
vars4 = (x,y,z,w)
q = (x-2*t)*(y-2*t)
forms = [v*(v-t)*(v-2*t) for v in vars4]+[q*v for v in (t,)+vars4]
P = [sp.Poly(f,t,*vars4) for f in forms]
mons = sorted(set.union(*(set(f.monoms()) for f in P)))
print("Rank of explicit nine cubics:",sp.Matrix(
    [[f.coeff_monomial(m) for m in mons] for f in P]).rank())

# A(Y)=Q[x,y,z,w]/(x^2,y^2,z^3,w^3). Both Q_split=xz and
# Q_cone=xz+y^2 have vertex p=[0:0:0:1] and x passes through p.
# They induce the same nonzero element xz of A, and xQ=0 in A.
# On x=0 the respective restrictions are 0 and y^2; compute both
# orders of the decomposition by exact standard-monomial counting.
box = set(product(range(2), range(2), range(3), range(3)))
def add(a,b): return tuple(x+y for x,y in zip(a,b))
def slices(power):
    image = {add(p,power) for p in box if add(p,power) in box}
    colon = {p for p in box if add(p,power) in box}
    return box-image, colon
def hv(S):
    c=Counter(map(sum,S))
    return tuple(c[i] for i in range(9))
B,C = slices((1,0,0,0))
E,G = slices((1,0,1,0))
a,b,c,e,g = map(hv,(box,B,C,E,G))
assert all(a[i]==b[i]+(c[i-1] if i>=1 else 0)
           ==e[i]+(g[i-2] if i>=2 else 0) for i in range(9))
assert G<=B and C<=E
print("Boundary control a,b,c,e,g:",a,b,c,e,g)

# Check the actual boundary algebras also pass the same depth-3
# necessary-condition recursion used in the exhaustive negative test.
@cache
def ci(ds):
    u=(1,)
    for d in ds:
        u=tuple(sum(u[max(0,i-d+1):i+1]) for i in range(len(u)+d-1))
    return u
@cache
def mac(v,i):
    result=0
    for j in range(i,0,-1):
        if not v: break
        k=j
        while comb(k+1,j)<=v: k+=1
        v-=comb(k,j); result+=comb(k+1,j+1)
    return result
@cache
def audit(h,ds,depth):
    u=ci(ds); pad=u+(0,)*(9-len(u))
    if any(not 0<=v<=n for v,n in zip(h,pad)): return False
    if not any(h): return True
    if h[0]!=1 or any(h[i+1]>mac(h[i],i)-int(i>=2 and h[i]>0)
                      for i in range(1,8)): return False
    if not depth: return True
    dual=tuple(n-v for n,v in zip(u,reversed(h[:len(u)])))+(0,)*(9-len(u))
    k=h[1]; types=[(3,)*k]
    if h[2]<comb(k+1,2): types.append((2,)+(3,)*(k-1))
    return audit(dual,ds,depth-1) and all(audit(h,s,depth-1) for s in types if s!=ds)
checks=[audit(v,ds,3) for v,ds in zip((a,b,c,e,g),(
    (3,3,3,3),(3,3,3),(2,3,3,3),(2,3,3,3),(3,3,3)))]
print("Depth-three checks on the sharp example:",checks)
assert all(checks)
```
