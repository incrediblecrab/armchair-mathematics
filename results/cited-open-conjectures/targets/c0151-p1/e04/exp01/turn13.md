```python
from itertools import combinations
import numpy as np
import sympy as S

A = np.array([[int(4 <= (i-j)%15 <= 11) for j in range(15)] for i in range(15)], dtype=np.int64)
assert all(A[i,j] for i,j in combinations((0,5,10),2))
assert not any(all(A[i,j] for i,j in combinations(C,2)) for C in combinations(range(15),4))

# Find compact full-support witnesses, including one with no dihedral symmetry.
a,b = np.meshgrid(np.arange(1,151),np.arange(1,61),indexing="ij")
a,b = a.ravel(),b.ravel()
base = np.tile(np.column_stack((a,b,np.ones_like(a),np.ones_like(a),b)),(1,3))
for edits in ((),(0,6)):
    X = base.copy()
    for i in edits:
        X[:,i] += 1
    n = X.sum(1)
    inc = X*(X@A)
    p = inc.sum(1)
    e = inc+np.roll(inc,-1,1)+np.roll(inc,-2,1)
    f = 4*n[:,None]**2*(4*n[:,None]**2-6*p[:,None]-6*e)+81*e**2
    sel = np.flatnonzero(f.max(1)<0)
    if not len(sel):
        print("No witnesses in this slice",edits)
        continue
    g = min(sel,key=lambda i:(int(n[i]),int(a[i]),int(b[i])))
    w = list(map(int,X[g]))
    N = sum(w)
    autos = [(s,r) for s in (-1,1) for r in range(15) if all(w[(s*i+r)%15]==w[i] for i in range(15))]
    Q = S.Matrix(A.tolist())*S.diag(*w)
    P,T,U = [(Q**k).trace() for k in (2,3,4)]
    poly = Q.charpoly().as_poly()
    roots = poly.intervals(eps=S.Rational(1,10**12))
    assert sum(m for _,m in roots)==15
    assert all(lo>0 or hi<=0 for (lo,hi),m in roots)
    rl,ru = roots[-1][0]
    target = S.Rational(4*N*N,9)
    certified = None
    for v in range(1,1001):
        u = S.floor(v*rl)
        r = u/v
        ell = r**3-T
        d = U-r**4
        if ell>0 and d>0 and target-P+ell**2/d>0 and poly.eval(r)<0:
            certified = (r,S.factor(target-P+ell**2/d))
            break
    assert certified
    dl = target-sum(m*hi**2 for (lo,hi),m in roots if lo>0)
    du = target-sum(m*lo**2 for (lo,hi),m in roots if lo>0)
    print("edits",edits,"a,b",int(a[g]),int(b[g]),"weights",w,"dihedral automorphisms",autos)
    print("N,P,T,U:",N,P,T,U,"minimum e, max F:",int(min(e[g])),int(max(f[g])))
    print("r with det(rI-Q)<0, certified margin:",certified)
    print("positive roots (floor,ceil in thousandths; multiplicity):",
          [(S.floor(1000*lo),S.ceiling(1000*hi),m) for (lo,hi),m in roots if lo>0])
    print("10^6 * (4N^2/9-s+) lies between",S.floor(10**6*dl),S.ceiling(10**6*du))
```
