```python
from itertools import combinations, product
from functools import lru_cache
from fractions import Fraction
from math import lcm
from collections import Counter
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def partitions(vertices):
    if not vertices:
        return ((),)
    v, *rest = vertices
    out = []
    for P in partitions(tuple(rest)):
        out.append(((v,),) + P)
        for i in range(len(P)):
            out.append(P[:i] + ((v,) + P[i],) + P[i+1:])
    return tuple(out)

def experiment(r):
    # Cover all q >= 9 at once. LP feasibility is only a relaxation;
    # every discarded LP branch must have an exact integer Farkas certificate.
    n = r + 1
    V = range(n)
    E = list(combinations(V, 2))
    t = len(E)
    eye = np.eye(t, dtype=int)
    def row(a, v, b):
        return (int(a), *map(int, v), int(b))  # a*q + v*m <= b
    z = np.zeros(t, dtype=int)
    inc = np.array([[int(v in e) for e in E] for v in V])
    base = [row(-1,z,-9)]
    for e in eye:
        base.extend((row(0,-e,0),row(-1,e,-1)))
    base.extend((row(-2*r,np.ones(t),-r),row(2*r,-np.ones(t),r)))
    base.extend(row(0,inc[i]-inc[i+1],0) for i in range(n-1))

    @lru_cache(None)
    def alternatives(h):
        opts = set()
        for abc in product(range(3), repeat=n):
            A = {i for i in V if abc[i]==1}
            B = {i for i in V if abc[i]==2}
            C = tuple(i for i in V if abc[i]==0)
            d = sum(h[i] for i in A)-sum(h[i] for i in B)
            w = tuple(int(i in B and j not in A)+int(j in B and i not in A)
                      for i,j in E)
            for P in partitions(C):
                block = {i:k for k,U in enumerate(P) for i in U}
                missing = tuple(k for k,(i,j) in enumerate(E)
                                if i in block and j in block and block[i]!=block[j])
                weights = sorted(w[k] for k in range(t) if k not in missing)
                if len(weights) <= 2*r:
                    continue
                # With odd q and B empty, component parities are known exactly.
                p = len(P) if B else sum(sum(h[i] for i in U)%2 for U in P)
                W = sum(weights[:2*r])
                slope = d+W
                if slope >= 0 and 9*slope-W+r*weights[2*r] > p-2:
                    continue
                # D has even parity, hence D<0 implies D_raw <= c-2 <= p-2.
                # All edges between distinct actual components must be absent.
                opts.add((missing,row(d,w,p-2)))
        return sorted(opts)

    checked = 0
    def feasible(extra):
        nonlocal checked
        rows = np.array(base+extra,dtype=np.int64)
        A,b = rows[:,:-1], rows[:,-1]
        # Always feasible after adding a common slack, with optimum >= 0
        # because the sequence-length equality occurs in both directions.
        res = linprog([0]*(t+1)+[1],
                      A_ub=np.column_stack((A,-np.ones(len(A)))), b_ub=b,
                      bounds=(None,None),method="highs")
        assert res.success, res.message
        if res.fun < 1e-8:
            return tuple(Fraction(float(x)).limit_denominator(10**6)
                         for x in res.x[:-1])
        y = [Fraction(float(-x)).limit_denominator(10**6)
             for x in res.ineqlin.marginals]
        L = lcm(*(x.denominator for x in y))
        y = [int(x*L) for x in y]
        assert min(y)>=0 and all(sum(v*int(a) for v,a in zip(y,col))==0
                                 for col in A.T)
        assert sum(v*int(a) for v,a in zip(y,b)) < 0
        checked += 1
        return None

    # Try the two low-degree vertices at q; alternatively omit the lowest
    # vertex and request 2q at every other vertex.
    targets = [(1,1)+(2,)*(n-2),(0,)+(2,)*(n-1)]
    paths = [([],())]
    for h in targets:
        opts = alternatives(h)
        nxt = []
        for extra,descr in paths:
            for missing,cut in opts:
                add = [row(0,eye[k],0) for k in missing]+[cut]
                sol = feasible(extra+add)
                if sol is not None:
                    nxt.append((extra+add,descr+((missing,cut),)))
                    if len(nxt)==1:
                        print("first surviving relaxation",r,h,"(q,m) =",
                              tuple(map(str,sol)),"cuts =",nxt[0][1],flush=True)
        print("r",r,"h",h,"candidate cut/partition rows",len(opts),
              "surviving paths",len(nxt),"exact Farkas exclusions so far",checked,
              flush=True)
        paths = nxt
        if not paths:
            print("ALL ODD q >= 9 EXCLUDED for K"+str(n),flush=True)
            break
        if len(paths)>150:
            print("stopping before path product; next step needs adaptive branching",flush=True)
            break

experiment(4)
experiment(5)
```
