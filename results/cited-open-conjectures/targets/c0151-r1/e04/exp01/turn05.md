```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS", "BLIS_NUM_THREADS"):
    os.environ[key] = "1"

from itertools import combinations
from functools import lru_cache
from collections import Counter
from fractions import Fraction as F
from time import monotonic
import networkx as nx
import numpy as np
import sympy as sp
from scipy.optimize import minimize

@lru_cache(None)
def partitions(k):
    def extend(c):
        if len(c) == k:
            yield c
        else:
            for h in range(min(2, max(c)+1)+1):
                yield from extend(c+(h,))
    return np.array(list(extend((0,))), dtype=np.int8)

def integer_witness(x, B, C, i, j):
    x = np.maximum(0, x)
    x = x/x.sum()
    k = len(x)
    for n in [*range(k, 301), 500, 1000, 10000, 100000, 1000000]:
        y = 1+(n-k)*x
        w = np.floor(y).astype(np.int64)
        w[np.argsort(w-y)[:n-int(w.sum())]] += 1
        assert w.min() > 0 and w.sum() == n
        if 9*(B@w).min() <= 4*n or 27*(w@B@w) <= 16*n*n:
            continue
        scores = C @ (w[i]*w[j])
        if scores.min() > 0:
            return w, scores
    return None

def search():
    rng = np.random.default_rng(413)
    start = monotonic()
    best, visited = {}, Counter()
    for g in nx.graph_atlas_g():
        k = g.number_of_edges()
        if len(g) != 7 or not 7 <= k <= 10:
            continue
        E = sorted(tuple(sorted(e)) for e in g.edges())
        B = np.array([[int(set(e).isdisjoint(f)) for f in E] for e in E])
        tri = [t for t in combinations(range(k),3)
               if all(B[a,b] for a,b in combinations(t,2))]
        I = [{i for i,e in enumerate(E) if a in e} for a in range(7)]
        I += [{i for i,e in enumerate(E) if set(e)<=set(z)} for z in combinations(range(7),3)]
        if not tri or any(all(s.intersection(t) for t in tri) for s in I):
            continue
        coloring = next(p for p in combinations(range(len(I)),4)
                        if len(set.union(*(I[h] for h in p))) == k)
        i,j = np.triu_indices(k,1)
        p = partitions(k)
        C = np.where(p[:,i] == p[:,j], 7*B[i,j], B[i,j]-1).astype(np.int8)
        D, T = B-4/9, B-16/27
        starts = [np.ones(k)/k] + [rng.dirichlet(np.ones(k)) for _ in range(6)]
        if k == 7:
            order = nx.cycle_basis(g)[0]
            idx = [E.index(tuple(sorted((order[h],order[(h+1)%7])))) for h in range(7)]
            for d in (1, 1.05, 1.1, 1.2):
                a = (7-d*d)/2
                c = 7*d-d*d-a
                x = np.empty(7)
                x[idx] = [a,1,c,1,a,d,d]
                starts.insert(0,x/x.sum())
        visited[k] += 1
        for x in starts:
            active = set()
            for step in range(24):
                vals = C @ (x[i]*x[j])
                slack = min(vals.min(), (D@x).min(), x@T@x)
                if k not in best or slack > best[k][0]:
                    best[k] = (float(slack), E, x.round(8).tolist())
                if slack > 1e-9:
                    witness = integer_witness(x,B,C,i,j)
                    if witness is not None:
                        w,scores = witness
                        n = int(w.sum())
                        print("Both tests fail with the actual chi=4. Cells:", E, "sizes:", w.tolist())
                        print("Clique of cells:", tri[0], "four independent covering sets:",
                              [sorted(I[h]) for h in coloring])
                        print("n:",n,"min degree/n:",F(int(min(B@w)),n),
                              "density:",F(int(w@B@w),n*n),"cutoff:",F(16,27))
                        h = int(scores.argmin())
                        same = p[h,i] == p[h,j]
                        z = w[i]*w[j]
                        M = int(z[same & (B[i,j]==1)].sum())
                        X = int(z[~same & (B[i,j]==0)].sum())
                        print("Partitions checked:",len(C),"minimum unnormalized 7M-X:",int(scores[h]),
                              "attained by:",p[h].tolist(),"M:",M,"X:",X)
                        poly = (sp.Matrix(B.tolist())*sp.diag(*map(int,w))).charpoly().as_poly()
                        roots = poly.intervals(eps=sp.Rational(1,10000))
                        lo = sum(m*max(0,l)**2 for (l,r),m in roots)
                        hi = sum(m*max(0,r)**2 for (l,r),m in roots)
                        print("Charpoly:",sp.factor(poly.as_expr()),"isolators:",roots)
                        print("s+ enclosure:",lo,hi,"target:",F(4*n*n,9))
                        return
                new = set(np.argsort(vals)[:8].tolist())
                if step and new <= active:
                    break
                active |= new
                Z = C[sorted(active)].astype(float)
                H = np.zeros((len(Z),k,k))
                H[:,i,j] = H[:,j,i] = Z/2
                def fun(y):
                    v,t = y[:-1],y[-1]
                    return np.r_[D@v, v@T@v, Z@(v[i]*v[j])]-t
                def jac(y):
                    v = y[:-1]
                    return np.column_stack((np.vstack((D,2*T@v,2*(H@v))),
                                            -np.ones(k+1+len(Z))))
                r = minimize(lambda y:-y[-1], np.r_[x,slack], jac=lambda y:np.r_[np.zeros(k),-1],
                             bounds=[(1e-8,1)]*k+[(-1,1)], method="SLSQP",
                             constraints=[dict(type="eq",fun=lambda y:y[:-1].sum()-1,
                                               jac=lambda y:np.r_[np.ones(k),0]),
                                          dict(type="ineq",fun=fun,jac=jac)],
                             options=dict(ftol=5e-12,maxiter=90))
                x = r.x[:-1]
            if monotonic()-start > 235:
                print("Reached time budget. Supports visited:",dict(visited),"best heuristic margins:",best)
                return
    print("Supports visited:",dict(visited),"best heuristic margins:",best)

search()
```
