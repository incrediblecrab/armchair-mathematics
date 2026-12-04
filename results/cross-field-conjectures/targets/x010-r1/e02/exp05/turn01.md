```python
import itertools
import numpy as np
import sympy as sp
from scipy.optimize import linprog

Q = sp.Rational
t = sp.symbols("t", real=True)
lo, hi = Q(-2), Q(5, 2)
rails = [(1 + 2*t/3, -1 + t/3), (-1 + t/3, 1 + 2*t/3)]
vertices = [(u.subs(t, e), v.subs(t, e)) for u, v in rails for e in (lo, hi)]
sites = []
for r, (u, v) in enumerate(rails):
    events = {lo: ["vertex"], hi: ["vertex"]}
    polys = [("u=0", u), ("v=0", v),
             ("tangent", sp.diff(v, t)*u - sp.diff(u, t)*3*v)]
    polys += [(f"K{j}", 3*(u-h)*v - u*(v-k)) for j, (h, k) in enumerate(vertices)]
    for label, expr in polys:
        poly = sp.Poly(expr, t)
        if not poly.is_zero:
            for z in sp.roots(poly, t):
                if z.is_real and lo <= z <= hi:
                    events.setdefault(z, []).append(label)
    for z in sorted(events, key=float):
        x = tuple(sp.expand(a.subs(t, z)) for a in (u, v))
        print(len(sites), "+-"[r], z, ",".join(events[z]), x)
        sites.append(x)

def inspect(X, title):
    xy = np.array(X, dtype=float)
    u, v = xy.T
    n = len(X)
    edges = list(itertools.combinations(range(n), 2))
    names = [f"p{i}" for i in range(n)] + [f"J{i},{j}" for i,j in edges]
    M = np.zeros((2*n+1, len(names)))
    M[0,:n] = 1
    for i in range(n):
        M[1+2*i:3+2*i,i] = [-u[i], -3*v[i]]
    for k,(i,j) in enumerate(edges,n):
        M[1+2*i:3+2*i,k] = xy[i]-xy[j]
        M[1+2*j:3+2*j,k] = xy[j]-xy[i]
    b = np.zeros(2*n+1)
    b[0] = 1
    for sign in (1,-1):
        c = np.r_[sign*u*u, np.zeros(len(edges))]
        res = linprog(c, A_eq=M, b_eq=b, method="highs-ds")
        print(title, "min" if sign==1 else "max", res.message)
        if res.success:
            print("A", sign*res.fun)
            print("primal", [(name, round(val,10)) for name,val in zip(names,res.x) if val>1e-8])
            print("dual", res.eqlin.marginals.round(9).tolist())
            print("tight", [name for name,slack in zip(names,res.lower.marginals) if abs(slack)<1e-8])
        mom = linprog(sign*u*u, A_eq=np.array([np.ones(n),u,v,u*v]),
                      b_eq=[1,0,0,0], method="highs-ds")
        if mom.success:
            print("moment-only A", sign*mom.fun, "support", np.flatnonzero(mom.x>1e-8).tolist())

inspect(sites, "dictionary rails")
for l,h in [(lo,Q(9,4)),(Q(-9,5),hi)]:
    X = [tuple(a.subs(t,z) for a in rail) for rail in rails for z in (l,h)]
    inspect(X, f"columns {l},{h}")
```
