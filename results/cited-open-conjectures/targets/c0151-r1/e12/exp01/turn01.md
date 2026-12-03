```python
import importlib.util
import shutil
from math import comb
import numpy as np
import sympy as S
from scipy.optimize import linprog

Q = S.Rational
x = S.symbols("x")
def poly(f):
    return S.Poly(f, x, domain=S.QQ)

# h = 1/25 + (4-x) sum_{j=0}^3 c_j (x/4)^j.
hs = [Q(1,25)] + [(4-x)*(x/4)**j for j in range(4)]
families = {}
for i, h in enumerate(hs):
    base = int(i == 0)
    p = poly(x**2*(1+x)**2*h)
    g = poly((1+x)**2*h-base).exquo(poly(4-x))
    items = [("negative", Q(-5,2), 0, poly(h)),
             ("positive", 0, 4, g)]
    for k in range(2,6):
        q = Q(k-1,k)
        f = poly(16*base - p.eval(5*q*x) - (k-1)*p.eval(-5*x/k)
                 - 25*q*poly(h).eval(0)*x*(1-x))
        if k == 5:
            f = f.exquo(poly(1-x))
        items.append((f"thin{k}", 0, 1, f))
    for name, a, b, f in items:
        families.setdefault((name,a,b), []).append(f)

def bernstein(f, a, b, d):
    z = poly(f.as_expr().subs(x,a+(b-a)*x))
    return [sum(z.nth(j)*Q(comb(i,j),comb(d,j)) for j in range(i+1))
            for i in range(d+1)]

def split(v):
    layers = [v]
    while len(layers[-1]) > 1:
        u = layers[-1]
        layers.append([(a+b)/2 for a,b in zip(u,u[1:])])
    return [u[0] for u in layers], [u[-1] for u in reversed(layers)]

def bern_rows(level):
    rows = []
    for (name,a,b), fs in families.items():
        d = max(int(f.degree()) for f in fs if not f.is_zero)
        cols = []
        for f in fs:
            cells = [bernstein(f,a,b,d)]
            for _ in range(level):
                cells = [w for v in cells for w in split(v)]
            cols.append([t for cell in cells for t in cell])
        for j, r in enumerate(zip(*cols)):
            rows.append(((name,j//(d+1),j%(d+1)),r))
    return rows

def point_rows(N):
    return [((name,t), tuple(f.eval(t) for f in fs))
            for (name,a,b), fs in families.items()
            for j in range(N+1) for t in [a+(b-a)*Q(j,N)]]

def fit(rows):
    R = np.asarray([r for _,r in rows], dtype=float)
    return linprog([0,0,0,0,-1], A_ub=np.c_[-R[:,1:],np.ones(len(R))],
                   b_ub=R[:,0], bounds=[(None,None)]*5, method="highs")

def obstruction(rows, result):
    ids = np.where(-result.ineqlin.marginals > 1.e-9)[0]
    V = S.Matrix([[1,*rows[j][1][1:]] for j in ids]).T
    sol = S.linsolve((V,S.Matrix([1,0,0,0,0])))
    if sol is S.EmptySet:
        return False
    w = list(next(iter(sol)))
    if any(v.free_symbols or v < 0 for v in w):
        return False
    value = sum(v*rows[j][1][0] for j,v in zip(ids,w))
    if value >= 0:
        return False
    print("EXACT POINT OBSTRUCTION: nonnegative weighted sum =", value)
    for j,v in zip(ids,w):
        print(rows[j][0], "weight", v, "affine row", rows[j][1])
    return True

for level in [2,4,6]:
    rows = bern_rows(level)
    ans = fit(rows)
    print("Bernstein subdivision",2**level,"margin",ans.x[-1] if ans.success else ans.message)
    if ans.success and ans.x[-1] > 1.e-8:
        c = [Q(round(v*10**10),10**10) for v in ans.x[:4]]
        mins = {}
        for (name,*_),r in rows:
            v = r[0]+sum(a*b for a,b in zip(r[1:],c))
            mins[name] = min(v,mins.get(name,v))
        if min(mins.values()) <= 0:
            continue
        h = sum(a*b for a,b in zip([1,*c],hs))
        p = x**2*(1+x)**2*h
        print("EXACT feasible c", c)
        print("minimum rational Bernstein coefficients", mins)
        print("5h(0), p'(4), 8:",5*h.subs(x,0),p.diff(x).subs(x,4),8)
        break
    pts = point_rows(64)
    pa = fit(pts)
    if pa.success and pa.x[-1] < -1.e-8 and obstruction(pts,pa):
        break
else:
    print("Undecided by these subdivisions.")
print("Available for joint flag fit:",
      {m:bool(importlib.util.find_spec(m)) for m in
       ("cvxpy","cvxopt","clarabel","scs","numba","pynauty")},
      {m:shutil.which(m) for m in ("geng","nauty-geng","cc")})
```
