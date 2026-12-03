```python
from itertools import product, permutations, combinations, combinations_with_replacement
from math import comb, prod, lcm, gcd
from fractions import Fraction
from time import monotonic
import numpy as np
from scipy.optimize import linprog
from pysat.solvers import Solver
from pysat.card import ITotalizer

def unrestricted(k, budget=90):
    # m=2; certify or improve the symmetric cut, with no coefficient restriction.
    start = monotonic()
    grid = list(product(range(3), repeat=k))
    ix = {r:i+1 for i,r in enumerate(grid)}
    N = len(grid)
    mons = [()] + [(i,) for i in range(k)] + list(combinations_with_replacement(range(k),2))
    F = np.array([[prod(r[i]-1 for i in mon) for mon in mons] for r in grid], dtype=int)
    def shift(r,j,d):
        a = list(r); a[j] += d
        return tuple(a)
    edges = [(ix[r], ix[shift(r,j,1)], prod(2 if r[h]==1 else 1 for h in range(k) if h!=j))
             for r in grid for j in range(k) if r[j]<2] # weights in units of 2 cube edges
    W = sum(w for _,_,w in edges)
    clauses = [[ix[(1,)*k]]] # complement symmetry; ties can first be removed by a positive shift
    top = N
    def fresh():
        nonlocal top
        top += 1
        return top
    uncut = []
    for a,b,w in edges:
        z = fresh() # equal endpoints force an uncut edge
        clauses += [[-a,-b,z],[a,b,z]]
        uncut.extend([z]*w)
    # Opposite checkerboard orientations require opposite mixed quadratic coefficients.
    for i,j in combinations(range(k),2):
        s = fresh()
        for r in grid:
            for a in range(1,3-r[i]):
                for b in range(1,3-r[j]):
                    u,v = shift(r,i,a),shift(r,j,b)
                    A,B,C,D = ix[r],ix[u],ix[v],ix[shift(u,j,b)]
                    clauses += [[-A,B,C,-D,s],[A,-B,-C,D,-s]]
    # The second difference along each fixed direction is constant.
    for v in product((-1,0,1), repeat=k):
        if next((t for t in v if t),0)!=1: continue
        s = fresh()
        for r in grid:
            a = tuple(x+y for x,y in zip(r,v))
            b = tuple(x-y for x,y in zip(r,v))
            if a in ix and b in ix:
                A,B,C = ix[a],ix[r],ix[b]
                clauses += [[-A,B,-C,s],[A,-B,C,-s]]
    autos = [[0]+[ix[tuple(2-r[p[j]] if flip[j] else r[p[j]] for j in range(k))]
                  for r in grid] for p in permutations(range(k)) for flip in product((0,1), repeat=k)]
    best = (2*k)*comb(2*k-1,k-1) # symmetric undirected cut, divided by 2
    T = ITotalizer(lits=uncut,ubound=W-best,top_id=top)
    clauses.extend(T.cnf.clauses)
    def integers(arr):
        fs = [Fraction(float(t)).limit_denominator(100000) for t in arr]
        D = lcm(*(x.denominator for x in fs))
        z = [int(x*D) for x in fs]
        g = gcd(*z)
        return [v//g for v in z]
    conflicts = 0
    with Solver(name='g4', bootstrap_with=clauses) as S:
        while monotonic()-start < budget and best < W:
            if not S.solve(assumptions=[-T.rhs[W-best-1]]):
                print("certified unrestricted optimum",k,"undirected cut",2*best,"LP conflicts",conflicts, flush=True)
                break
            positives = set(t for t in S.get_model() if 1<=t<=N)
            sign = np.array([1 if a in positives else -1 for a in range(1,N+1)])
            A = F*sign[:,None]
            dual = linprog(np.zeros(N), A_eq=np.vstack((A.T,np.ones(N))),
                           b_eq=[0]*len(mons)+[1],method='highs')
            if dual.success:
                c = integers(dual.x)
                assert min(c)>=0 and max(c)>0 and all(sum(a*int(b) for a,b in zip(c,col))==0 for col in A.T)
                bad = [(-(i+1) if sign[i]>0 else i+1) for i in range(N) if c[i]]
                orbit = {tuple(sorted((1 if z>0 else -1)*perm[abs(z)] for z in bad)) for perm in autos}
                for cl in orbit:
                    S.add_clause(list(cl)); S.add_clause([-z for z in cl])
                conflicts += 1
            else:
                primal = linprog(np.zeros(len(mons)),A_ub=-A,b_ub=-np.ones(N),
                                 bounds=(None,None), method='highs')
                assert primal.success
                c = integers(primal.x)
                assert all(sum(x*int(y) for x,y in zip(c,row))>0 for row in A)
                score = sum(w for a,b,w in edges if sign[a-1]!=sign[b-1])
                assert score>best
                best = score
                print("improved",k,"undirected cut",2*score,"centered coefficients incl constant",c,flush=True)
        else:
            print("stopped",k,"best undirected cut",2*best,"LP conflicts",conflicts,flush=True)
    T.delete()

for k in (2,3):
    unrestricted(k)
```
