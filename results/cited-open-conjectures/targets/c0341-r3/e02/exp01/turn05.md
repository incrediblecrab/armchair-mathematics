```python
import os
for k in ("OMP_NUM_THREADS","OPENBLAS_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import time
from functools import lru_cache
import networkx as nx
import numpy as np
from pysat.solvers import Solver

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L0 = (2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3)
F = (5,7,8,10,11)
old = {e for e,l in enumerate(L0) if l==1}
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path)<7 and v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])

# Search the complementary neighborhood: bound the number of old unit
# edges lost, with NO bound on the number of new ones or on their locations.
# Disjoint length boxes are recursively split only on actual odd-girth
# clauses. Checking a coloring at the lower corner certifies the entire box.
def x(v,c):
    return 7*v+c+1
def guard(e,l):
    return 85+5*e+l-1
cols = range(7)
clauses = [[x(0,c)] for c in range(3)]
for v in G:
    clauses += [[-x(v,c) for c in j] for j in it.combinations(cols,4)]
    clauses += [[x(v,c) for c in j] for j in it.combinations(cols,5)]
for e,(u,v) in enumerate(E):
    for l in range(1,6):
        for j in it.combinations(cols,l//2+1):
            clauses.append([-guard(e,l)]+[-x(u,c) for c in j]+
                           [(-1 if l%2 else 1)*x(v,c) for c in j])
color = Solver(name='g4',bootstrap_with=clauses)
T = [sum(1<<c for c in j) for j in it.combinations(cols,3)]
ti = {t:i for i,t in enumerate(T)}
adj = np.array([[(t&u)==0 for u in T] for t in T],dtype=bool)
walk = [np.eye(35,dtype=bool)]
for _ in range(10):
    walk.append(walk[-1] @ adj)
assert all(a.all() for a in walk[6:])

@lru_cache(None)
def parts(s,k):
    if k==1:
        return [(s,)]
    return [(i,)+rest for i in range(s+1) for rest in parts(s-i,k-1)]

def setup(f):
    flips = {e for i,e in enumerate(F) if f>>i&1}
    P = [(l%2)^(e in flips) for e,l in enumerate(L0)]
    base = tuple(2-p for p in P)
    levels = tuple(3 if p else 2 for p in P)
    top = sum(((1<<n)-1)<<(3*e) for e,n in enumerate(levels))
    cnf = set()
    for c in cycles:
        b = sum(base[e] for e in c)
        if b>7 or b%2==0:
            continue
        for js in parts((7-b)//2,len(c)):
            cnf.add(sum(1<<(3*e+j) for e,j in zip(c,js) if j<levels[e]))
    return base,top,tuple(sorted(cnf,key=int.bit_count))

domains = [setup(f) for f in range(32)]
down = {}
up = {}
for i in range(90):
    bit = 1<<i
    down[bit] = ((1<<(i%3+1))-1)<<(i-i%3)
    up[bit] = (7<<(i-i%3)) & ~(bit-1)

class Limit(Exception):
    pass
class Candidate(Exception):
    pass

def sweep(label,patterns,units,seconds,maxloss):
    start = time.monotonic()
    stop = start+seconds
    units = sorted(units)
    stats = [0,0,0]
    def tree(lo,hi,clauses,base):
        stats[0] += 1
        if stats[0]%256==0 and time.monotonic()>stop:
            raise Limit
        while True:
            pending = []
            force = 0
            branch = 0
            size = 100
            for r in clauses:
                if r&lo:
                    continue
                q = r&hi
                n = q.bit_count()
                if not n:
                    return
                if n==1:
                    force |= down[q]
                elif n<size:
                    size,branch = n,q
                pending.append(q)
            if not force:
                break
            lo |= force
            clauses = pending
        # Too-short odd cycles may occur at this lower corner. Trying a
        # coloring is harmless and can prove the box before subdivision.
        L = tuple(b+2*((lo>>(3*e))&7).bit_count() for e,b in enumerate(base))
        assumptions = [guard(e,l) for e,l in enumerate(L) if l<=5]
        color.conf_budget(1800)
        ans = color.solve_limited(assumptions=assumptions)
        if ans:
            pos = {t for t in color.get_model() if 0<t<=84}
            sets = [ti[sum(1<<c for c in cols if x(v,c) in pos)] for v in range(12)]
            assert all(walk[l][sets[u],sets[v]] for (u,v),l in zip(E,L))
            stats[1] += 1
            return
        if not pending:
            assert all((s:=sum(L[e] for e in c))%2==0 or s>=9 for c in cycles)
            print("ELIGIBLE PROFILE FOR FRACTIONAL PRICING",L,"color solver",ans,flush=True)
            raise Candidate
        stats[2] += 1
        while branch:
            bit = branch&-branch
            tree(lo|down[bit],hi,pending,base)
            hi &= ~up[bit]
            branch ^= bit
    prev = [0,0,0]
    for loss in range(maxloss+1):
        cases = 0
        try:
            for lost_tuple in it.combinations(units,loss):
                lost = set(lost_tuple)
                for f in patterns:
                    if time.monotonic()>stop:
                        raise Limit
                    base,hi,cnf = domains[f]
                    assert all(base[e]==1 for e in units)
                    lo = sum(1<<(3*e) for e in lost)
                    for e in units:
                        if e not in lost:
                            hi &= ~(7<<(3*e))
                    tree(lo,hi,cnf,base)
                    cases += 1
        except Limit:
            print(label,"UNRESOLVED loss",loss,"finished boxes of unit choices/parity",cases,
                  "nodes,verified colorings,splits",stats,"seconds",round(time.monotonic()-start,2),flush=True)
            return
        print(label,"COMPLETE loss exactly",loss,"unit choices x parities",cases,
              "nodes,verified colorings,splits",[a-b for a,b in zip(stats,prev)],
              "seconds",round(time.monotonic()-start,2),flush=True)
        prev = stats.copy()

try:
    sweep("original parity; any new unit edges",range(1),old,85,12)
    sweep("32 patch parities; any new unit edges",range(32),old-set(F),165,8)
except Candidate:
    pass
color.delete()
```
