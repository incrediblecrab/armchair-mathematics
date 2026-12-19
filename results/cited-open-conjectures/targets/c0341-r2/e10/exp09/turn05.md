```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
from itertools import combinations
from functools import reduce
from fractions import Fraction
from math import lcm
from collections import Counter
import time
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.formula import WCNF
from pysat.examples.rc2 import RC2

start = time.monotonic()
def edge(u,v):
    return tuple(sorted((u,v)))
def boundary(p):
    return [edge(x,y) for x,y in zip(p,p[1:]+p[:1])]
G = nx.dodecahedral_graph()
faces = [(0,1,2,3,19),(0,1,8,9,10),(0,10,11,18,19)]
inner = [(0,10),(3,10),(4,5),(5,6),(5,9),(6,7),(6,10),(7,8),(8,9),(9,10)]
for j,f in enumerate(faces):
    z = [f[(i-4)%5] for i in range(5)] + list(range(20+6*j,26+6*j))
    G.add_edges_from((z[u],z[v]) for u,v in inner)
edges = sorted(edge(*e) for e in G.edges)
cycles = set()
def walk(p):
    if len(p)==5:
        if p[1]<p[-1] and G.has_edge(p[-1],p[0]):
            cycles.add(tuple(sorted(edges.index(e) for e in boundary(p))))
    else:
        for v in G[p[-1]]:
            if v>p[0] and v not in p:
                walk(p+[v])
for u in G:
    walk([u])
assert len(cycles)==33
cycles = sorted(cycles)

# Select a reproducible test in the prioritized stratum: smallest globally
# minimal F with every rim hit twice or more, for image-of-4 positions (0,0,0).
cnf = WCNF()
fresh = len(edges)
for c in cycles:
    cnf.append([i+1 for i in c])
for f in faces:
    ids = [edges.index(e)+1 for e in boundary(f)]
    for omit in ids:
        cnf.append([i for i in ids if i!=omit])
for i in range(len(edges)):
    witnesses = []
    for c in cycles:
        if i not in c:
            continue
        fresh += 1
        witnesses.append(fresh)
        for j in c:
            if j!=i:
                cnf.append([-fresh,-(j+1)])
    cnf.append([-(i+1)]+witnesses)
    cnf.append([-(i+1)],weight=1)
with RC2(cnf) as rc:
    pos = set(rc.compute())
F = [e for i,e in enumerate(edges) if i+1 in pos]
idx = {edges.index(e) for e in F}
assert all(idx.intersection(c) for c in cycles)
assert all(any(idx.intersection(c)=={i} for c in cycles) for i in idx)
print("F =",F,"rim hits =", [len(set(F)&set(boundary(f))) for f in faces],flush=True)

n = len(G)
sets = list(nx.find_cliques(nx.complement(G)))
A = np.zeros((len(sets),n),dtype=np.int8)
for i,s in enumerate(sets):
    A[i,s]=1
print("seed maximal independent sets:",len(sets),"endpoint choices:",2**len(F),flush=True)

# Floating simplex only proposes certificates. Every returned optimum has
# matching integer primal/dual certificates checked on the actual graph.
def integerize(v):
    a = [Fraction(float(t)).limit_denominator(100000) for t in v]
    den = reduce(lcm,(t.denominator for t in a),1)
    assert den < 10**9
    return np.array([int(t*den) for t in a],dtype=np.int64),den
pool = set(range(min(16,len(sets))))
def lp(d):
    while True:
        ids = sorted(pool)
        mat = A[ids]
        r = linprog(-d.astype(float),A_ub=mat,b_ub=np.ones(len(ids)),
                    bounds=(0,1),method="highs-ds")
        assert r.success,r.message
        w,M = integerize(r.x)
        val = A @ w
        if val.max()<=M:
            break
        ids2 = np.flatnonzero(val>M)
        pool.update(ids2[np.argsort(val[ids2])[-10:]].tolist())
    # Bounds w_i<=1 correspond to extra singleton independent-set rows.
    y,Q = integerize(np.r_[-r.ineqlin.marginals,-r.upper.marginals])
    cov = y[:len(ids)] @ mat + y[len(ids):]
    assert w.min()>=0 and y.min()>=0 and np.all(cov>=Q*d)
    obj = Fraction(int(d@w),M)
    assert obj==Fraction(int(sum(y)),Q)
    return obj,w,M,cov,Q

best = Fraction(0)
bestw = None
stats = Counter()
closed = 0
covers = []
deadline = start+245
def search(d,remaining):
    global best,bestw,closed
    if time.monotonic()>deadline:
        raise TimeoutError
    stats["nodes"]+=1
    for ub,cov,Q in reversed(covers):
        if ub<=best and np.all(cov>=Q*d):
            stats["reused covers"]+=1
            closed+=1<<len(remaining)
            return
    ub,w,M,cov,Q = lp(d)
    stats["exact LPs"]+=1
    W = int(w.sum())
    C = sum(min(int(w[u]),int(w[v])) for u,v in F)
    realized = Fraction(2*W-C,M)
    if realized>best:
        best,bestw = realized,(w.tolist(),W,M,C)
    covers.append((ub,cov,Q))
    if ub<=best:
        closed+=1<<len(remaining)
        return
    assert remaining
    uv = max(remaining,key=lambda e:(min(w[list(e)]),sum(w[list(e)]),e))
    rest = tuple(e for e in remaining if e!=uv)
    for u in sorted(uv,key=lambda u:w[u]):
        child=d.copy()
        child[u]-=1
        search(child,rest)
try:
    search(np.full(n,2,dtype=int),tuple(F))
    print("All endpoint choices certified; exact maximum =",best)
except TimeoutError:
    print("Partial endpoint search; certified closed =",closed,"of",2**len(F))
print("Best attained (2W-C)/M =",best,"integer certificate (w,W,M,C) =",bestw)
print("Branch statistics:",dict(stats),"covered endpoint choices:",closed,"seconds:",round(time.monotonic()-start,1))
```
