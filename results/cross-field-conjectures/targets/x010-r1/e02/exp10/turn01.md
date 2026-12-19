```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

R = s.Rational
u, v, y = s.symbols("u v y", real=True)
U, D, T, F = (v-u)/2, (2*u-v)/4, v-u/3, -v

for t in (R(1,8), R(1,2)):
    sides = dict(U=U-1, D=D-1, T=T-1-t, F=F-1-t, C=U+T-R(9,4))
    hubs = {}
    for a,b in it.combinations(sides,2):
        sol = s.solve([sides[a],sides[b]], [u,v], dict=True)
        if sol and u in sol[0] and v in sol[0] and all(g.subs(sol[0]) <= 0 for g in sides.values()):
            hubs[a+b] = (sol[0][u], sol[0][v])
    print("\nt =", t, "vertices =", hubs)
    sites = []
    for side, ux in [('U',y-2), ('D',2+y/2)]:
        ends = [b for label,(a,b) in hubs.items() if side in label]
        lo,hi = min(ends),max(ends)
        candidates = {lo:{'endpoint'},hi:{'endpoint'}}
        g = sides[side]
        tests = [('u=0',ux), ('v=0',y),
                 ('tangent',g.diff(u)*ux+2*g.diff(v)*y)]
        tests += [(h,(ux-2*a)*y+ux*b) for h,(a,b) in hubs.items()]
        for label,poly in tests:
            if s.expand(poly)==0:
                continue
            for z in s.real_roots(poly,y):
                if lo <= z <= hi:
                    candidates.setdefault(z,set()).add(label)
        print(side, "dictionary contacts (index, v, sources):")
        for z in sorted(candidates,key=float):
            print(len(sites), z, sorted(candidates[z]))
            sites.append((ux.subs(y,z),z))

    X = np.array(sites,dtype=float)
    n = len(X)
    edges = list(it.combinations(range(n),2))
    M = np.zeros((2*n+1,n+len(edges)))
    M[-1,:n] = 1
    for i,x in enumerate(X):
        M[2*i:2*i+2,i] = -x*[1,2]
    for k,(i,j) in enumerate(edges,n):
        M[2*i:2*i+2,k] = X[i]-X[j]
        M[2*j:2*j+2,k] = X[j]-X[i]
    rhs = np.r_[np.zeros(2*n),1.]
    c = np.r_[-X[:,1]**2,np.zeros(len(edges))]
    res = linprog(c,A_eq=M,b_eq=rhs,method='highs-ds')
    assert res.success, res.message
    print("full force LP B estimate", -res.fun)
    print("p",[(i,round(w,10)) for i,w in enumerate(res.x[:n]) if w>1e-8])
    print("J",[(e,round(w,10)) for e,w in zip(edges,res.x[n:]) if w>1e-8])
    print("dual rows",np.round(res.eqlin.marginals[:-1].reshape(-1,2),8).tolist())
    H = np.array([np.ones(n),X[:,0],X[:,1],X[:,0]*X[:,1]])
    m = linprog(c[:n],A_eq=H,b_eq=[1,0,0,0],method='highs-ds')
    print("moments-only B estimate", -m.fun, "support",np.flatnonzero(m.x>1e-8).tolist())
```
