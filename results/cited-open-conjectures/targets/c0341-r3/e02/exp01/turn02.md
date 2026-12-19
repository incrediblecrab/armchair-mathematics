```python
import os
for key in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"

import itertools as it
import time
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from pysat.solvers import Solver
from scipy.optimize import linprog

# Exhaust the adjacent-face neighborhoods exactly; do not infer anything
# about the free-length MILP from its time-limited incumbent.
G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
L0 = np.array([2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3])
cycles = []
def dfs(s, path):
    for v in G[path[-1]]:
        if v == s and len(path) >= 3 and path[1] < path[-1]:
            cycles.append(tuple(ei[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path) < 7 and v > s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])
faces = [c for c in cycles if len(c)==3]

# Reusable SAT oracle. A guard for length 2q+1 forbids q+1
# common colors; for 2q it forbids q+1 colors in U minus V.
def x(v,c):
    return 7*v+c+1
def guard(e,l):
    return 85+5*e+l-1
C = range(7)
clauses = []
for v in G:
    clauses += [[-x(v,c) for c in J] for J in it.combinations(C,4)]
    clauses += [[x(v,c) for c in J] for J in it.combinations(C,5)]
clauses += [[x(0,c)] for c in range(3)]
for e,(u,v) in enumerate(E):
    for l in range(1,6):
        for J in it.combinations(C,l//2+1):
            clauses.append([-guard(e,l)]+[-x(u,c) for c in J]+
                           [(-1 if l%2 else 1)*x(v,c) for c in J])
sat = Solver(name="g4",bootstrap_with=clauses)

# Independent exact verification of path extension by walks in KG(7,3).
triples = [sum(1<<c for c in J) for J in it.combinations(C,3)]
ti = {t:i for i,t in enumerate(triples)}
adj = np.array([[(t & u)==0 for u in triples] for t in triples],dtype=bool)
walk = [np.eye(35,dtype=bool)]
for _ in range(10):
    walk.append(walk[-1] @ adj)
assert walk[6].all() and walk[7].all()
bits = ((np.arange(4096)[:,None] >> np.arange(12)) & 1)
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
eq = np.vstack([np.ones(4096,dtype=int),bits.T])
rhs = np.array([7]+[3]*12)

def check(L):
    assumptions = [guard(e,int(l)) for e,l in enumerate(L) if l<=5]
    sat.conf_budget(1200)
    ans = sat.solve_limited(assumptions=assumptions)
    if ans:
        pos = set(t for t in sat.get_model() if t>0)
        sets = [ti[sum(1<<c for c in C if x(v,c) in pos)] for v in range(12)]
        assert all(walk[l][sets[u],sets[v]] for (u,v),l in zip(E,L))
        return "integral"
    D = B ^ (L%2)
    res = linprog(np.zeros(4096),A_eq=eq,b_eq=rhs,A_ub=D.T,b_ub=L,method="highs")
    if res.success:
        ids = np.flatnonzero(res.x>1e-10)
        fs = [Fraction(float(t)).limit_denominator(100000) for t in res.x[ids]]
        h = lcm(*(f.denominator for f in fs))
        n = np.array([int(f*h) for f in fs],dtype=object)
        if all(eq[:,ids]@n==rhs.astype(object)*h) and all(D[ids].T@n<=L.astype(object)*h):
            return "fractional"
    print("REQUIRES EXACT PRICING",L.tolist(),"SAT",ans,"LP",res.status,flush=True)
    return "unresolved"

# For each of 30 shared edges free all five lengths, including parities,
# on its two incident triangles. Outside that patch retain the reference
# lengths. Compare only same-parity lengths when pruning by monotonicity.
shape = (10,)*5
grid = np.indices(shape,dtype=np.int16)+1
subsum = {j:sum((grid[i] for i in range(5) if j>>i&1),
                start=np.zeros(shape,dtype=np.int16)) for j in range(32)}
start = time.monotonic()
tot = dict(eligible=0,frontier=0,integral=0,fractional=0,unresolved=0)
done = 0
for shared in [5]+[e for e in range(30) if e!=5]:
    F = sorted(set.union(*(set(c) for c in faces if shared in c)))
    assert len(F)==5
    idx = {e:i for i,e in enumerate(F)}
    mins = {}
    for c in cycles:
        j = sum(1<<idx[e] for e in c if e in idx)
        d = sum(int(L0[e]) for e in c if e not in idx)
        if d+j.bit_count()<=7:
            key = (j,d%2)
            mins[key] = min(d,mins.get(key,100))
    ok = np.ones(shape,dtype=bool)
    for (j,p),d in mins.items():
        v = subsum[j]+d
        ok &= (v>=9) | ((v%2)==0)
    frontier = ok.copy()
    for i in range(5):
        dst = [slice(None)]*5
        src = dst.copy()
        dst[i]=slice(2,None); src[i]=slice(None,-2)
        frontier[tuple(dst)] &= ~ok[tuple(src)]
    counts = dict(integral=0,fractional=0,unresolved=0)
    for coords in np.argwhere(frontier):
        L = L0.copy()
        L[F] = coords+1
        counts[check(L)] += 1
        if time.monotonic()-start>260:
            break
    nf = int(frontier.sum())
    complete = sum(counts.values())==nf
    print("shared",shared,"free",F,"eligible",int(ok.sum()),"minimal",nf,
          "checked",counts,"complete",complete,flush=True)
    if not complete:
        break
    done += 1
    tot["eligible"] += int(ok.sum())
    tot["frontier"] += nf
    for k,v in counts.items():
        tot[k] += v
print("complete patches",done,"patch-indexed totals",tot,
      "seconds",round(time.monotonic()-start,2))
sat.delete()
```
