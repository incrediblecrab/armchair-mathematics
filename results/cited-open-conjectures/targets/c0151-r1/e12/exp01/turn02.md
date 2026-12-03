```python
from math import comb
from itertools import combinations
import importlib.util
import shutil
import numpy as np
import sympy as S
from scipy.optimize import linprog

Q = S.Rational
x = S.symbols("x")
def P(f):
    return S.Poly(f, x, domain=S.QQ)

hs = [P(Q(1,25))] + [P((4-x)*(x/4)**j) for j in range(4)]
ps = [P(x**2*(1+x)**2)*h for h in hs]
families = {}
for i, (h,p) in enumerate(zip(hs,ps)):
    b = int(i == 0)
    g = (P((1+x)**2)*h-P(b)).exquo(P(4-x))
    items = [("negative", Q(-5,2), Q(0), h), ("positive", Q(0), Q(4), g)]
    for k in range(2,6):
        q = Q(k-1,k)
        f = (P(16*b) - p.compose(P(5*q*x))
             - (k-1)*p.compose(P(-Q(5,k)*x))
             - P(25*q*h.eval(0)*x*(1-x)))
        if k == 5:
            f = f.exquo(P(1-x))
        items.append((f"thin{k}", Q(0), Q(1), f))
    for name,a,d,f in items:
        families.setdefault((name,a,d), []).append(f)

def bernstein(f, a, b, d):
    z = f.compose(P(a+(b-a)*x))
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
        for j,r in enumerate(zip(*cols)):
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
    ids = np.flatnonzero(-result.ineqlin.marginals > 1.e-10).tolist()
    for k in range(1,min(5,len(ids))+1):
        for js in combinations(ids,k):
            V = S.Matrix([[1,*rows[j][1][1:]] for j in js]).T
            sol = S.linsolve((V,S.Matrix([1,0,0,0,0])))
            if not sol:
                continue
            w = list(next(iter(sol)))
            if any(v.free_symbols or v < 0 for v in w):
                continue
            value = sum(v*rows[j][1][0] for j,v in zip(js,w))
            if value < 0:
                print("EXACT POINT OBSTRUCTION: nonnegative weighted sum =", value)
                for j,v in zip(js,w):
                    print(rows[j][0], "weight", v, "affine row", rows[j][1])
                return True
    return False

for level in [2,4,6]:
    rows = bern_rows(level)
    ans = fit(rows)
    print("Bernstein cells per interval",2**level,"margin",ans.x[-1] if ans.success else ans.message)
    if ans.success and ans.x[-1] > 1.e-8:
        c = [Q(round(v*10**10),10**10) for v in ans.x[:4]]
        mins = {}
        for (name,*_),r in rows:
            v = r[0]+sum(a*b for a,b in zip(r[1:],c))
            mins[name] = min(v,mins.get(name,v))
        if min(mins.values()) > 0:
            h = hs[0] + sum((a*b for a,b in zip(c,hs[1:])),P(0))
            p = P(x**2*(1+x)**2)*h
            print("EXACT feasible c", c)
            print("minimum rational Bernstein coefficients", mins)
            print("5h(0), p'(4), 8:",5*h.eval(0),p.diff().eval(4),8)
            # Diagnostic only: true trace, not an eight-slot injective estimator.
            def parts(n,k,lo=1):
                if k == 1:
                    if n >= lo:
                        yield (n,)
                else:
                    for m in range(lo,n//k+1):
                        for tail in parts(n-m,k-1,m):
                            yield (m,)+tail
            worst = None
            fails = tested = 0
            coeff = [p.nth(j) for j in range(9)]
            for n in range(2,21):
                for k in range(2,min(n,5)+1):
                    for sizes in parts(n,k):
                        if k == 5 and sizes[0] == sizes[-1]:
                            continue
                        B = np.tile(np.array(sizes,dtype=np.int64),(k,1))
                        np.fill_diagonal(B,0)
                        Z = B.copy()
                        tr = Q(0)
                        for j in range(2,9):
                            Z = Z@B
                            tr += coeff[j]*Q(5,n)**j*int(np.trace(Z))
                        tested += 1
                        fails += int(bool(tr > 16))
                        if worst is None or tr > worst[0]:
                            worst = (tr,sizes)
            print("complete multipartite trace probe: tested, above cap, maximum (excluding balanced T5)",
                  tested,fails,worst)
            break
    pts = point_rows(64)
    pa = fit(pts)
    if pa.success and pa.x[-1] < -1.e-8 and obstruction(pts,pa):
        break
else:
    print("Undecided by these subdivisions.")
print("Solver availability:",
      {m:bool(importlib.util.find_spec(m)) for m in
       ("cvxpy","cvxopt","clarabel","scs","numba","pynauty","torch")},
      {m:shutil.which(m) for m in ("geng","nauty-geng","cc")})
```
