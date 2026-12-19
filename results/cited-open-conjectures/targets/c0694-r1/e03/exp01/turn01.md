```python
from collections import Counter
from math import factorial, prod, lcm, gcd
import numpy as np
import sympy as s
from sympy.matrices.normalforms import hermite_normal_form
from scipy.optimize import milp, Bounds, LinearConstraint

n = 16

def partitions(k, cap):
    if k == 0:
        yield ()
    for j in range(min(k, cap), 0, -1):
        for p in partitions(k-j, j):
            yield (j,) + p

def typ(*parts):
    return tuple(sorted(parts + (1,)*(n-sum(parts)), reverse=True))

def short(p):
    return tuple(k for k in p if k > 1)

def size(p):
    return factorial(n) // prod(k**m * factorial(m) for k,m in Counter(p).items())

def neighbors(p):
    out = Counter()
    for i, a in enumerate(p):
        rest = p[:i] + p[i+1:]
        for k in range(1, a//2+1):
            q = tuple(sorted(rest + (k,a-k), reverse=True))
            out[q] += a if 2*k != a else a//2
        for j in range(i+1, len(p)):
            b = p[j]
            q = tuple(sorted(p[:i]+p[i+1:j]+p[j+1:]+(a+b,), reverse=True))
            out[q] += a*b
    assert sum(out.values()) == 120
    return out

P = sorted(partitions(n,n), key=lambda p: (n-p.count(1),p), reverse=True)
E = [p for p in P if (n-len(p))%2 == 0]
D = [p for p in P if (n-len(p))%2 == 1]
di = {p:i for i,p in enumerate(D)}
A = s.zeros(len(D),len(E))
for j,p in enumerate(E):
    for q,h in neighbors(p).items():
        A[di[q],j] = h
        assert h*size(p) == neighbors(q)[p]*size(q)
b = s.Matrix([size(p) for p in D])
fixed = {typ():1, typ(3):0, typ(2,2):0}
r4 = di[typ(4)]
print("4-cycle row after exclusions:",
      [(short(p),int(A[r4,j])) for j,p in enumerate(E) if A[r4,j] and p not in fixed],
      "RHS", b[r4], flush=True)

M = A.copy()
rhs = b.copy()
for p,v in fixed.items():
    row = s.zeros(1,len(E))
    row[E.index(p)] = 1
    M = M.col_join(row)
    rhs = rhs.col_join(s.Matrix([v]))
R,piv = M.row_join(rhs).rref()
print("odd rows, even columns, augmented rank:",len(D),len(E),len(piv),flush=True)
if len(E) in piv:
    print("Inconsistent already over Q.")
    raise SystemExit
free = [j for j in range(len(E)) if j not in piv]
k = len(free)
print("free class counts, in order:", [short(E[j]) for j in free],flush=True)

# All rational solutions are x=u+V*f, where f are actual class counts.
u = s.zeros(len(E),1)
V = s.zeros(len(E),k)
for i,j in enumerate(piv):
    u[j] = R[i,-1]
    for h,col in enumerate(free):
        V[j,h] = -R[i,col]
for h,j in enumerate(free):
    V[j,h] = 1
assert M*u == rhs and M*V == s.zeros(M.rows,k)

def bezout(a,b):
    if not b:
        return a,1,0
    g,x,y = bezout(b,a%b)
    return g,y,x-(a//b)*y

# Intersect Z^k with each exact integrality congruence for a pivot count.
f0 = s.zeros(k,1)
L = s.eye(k)
for j in range(len(E)):
    d = lcm(*(int(s.denom(x)) for x in [u[j],*V[j,:]]))
    if d == 1:
        continue
    a = d*V[j,:]
    off = int(d*u[j]+(a*f0)[0]) % d
    t = [int(x)%d for x in a*L]
    common = gcd(d,*t)
    if off%common:
        print("Integer lattice contradiction at",short(E[j]),"modulus",d,
              "prior free origin",list(f0),"prior basis",L.tolist(),
              "transformed row",t,"offset",off,"gcd",common,flush=True)
        raise SystemExit
    if common == d:
        continue
    U = s.eye(k)
    for h in range(1,k):
        if not t[h]:
            continue
        a0,ah = t[0],t[h]
        g,x,y = bezout(a0,ah)
        col0,colh = U[:,0],U[:,h]
        U[:,0] = x*col0+y*colh
        U[:,h] = -(ah//g)*col0+(a0//g)*colh
        t[0],t[h] = g,0
    m = d//common
    z = ((-off//common)*pow(t[0]//common,-1,m))%m
    L = L*U
    f0 += z*L[:,0]
    L[:,0] *= m
    L = hermite_normal_form(L)
    for h in reversed(range(k)):
        f0 -= (f0[h]//L[h,h])*L[:,h]

x0, B = u+V*f0, V*L
assert all(v.is_Integer for v in [*x0,*B])
print("integral solution lattice: free origin",list(f0),"basis",L.tolist(),flush=True)
upper = s.Matrix([size(p) for p in E])

def verify(z):
    x = x0+B*s.Matrix(k,1,z)
    if any(not (0 <= x[j] <= upper[j]) for j in range(len(E))):
        return False
    assert M*x == rhs and sum(x) == factorial(14)
    print("EXACT integer witness: free counts",[int(x[j]) for j in free],
          "a5",x[E.index(typ(5))],"a42",x[E.index(typ(4,2))],
          "sum",sum(x),"all orbit bounds and original equations verified",flush=True)
    return True

if not verify([0]*k) and k:
    # Numerical search only for a candidate; accept solely by exact verification.
    C = np.array(B.tolist(),dtype=float)
    scale = np.maximum(1,np.max(np.abs(C),axis=1))
    lb = np.array((-x0).T.tolist()[0],dtype=float)/scale
    ub = np.array((upper-x0).T.tolist()[0],dtype=float)/scale
    res = milp(np.zeros(k),integrality=np.ones(k),bounds=Bounds(-np.inf,np.inf),
               constraints=LinearConstraint(C/scale[:,None],lb,ub),
               options={"time_limit":45})
    if res.x is None or not verify([int(round(t)) for t in res.x]):
        print("No verified nonnegative witness from search:",res.message)
```
