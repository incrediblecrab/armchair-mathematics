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

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ei = {e:i for i,e in enumerate(E)}
L0 = np.array([2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3])
P0 = L0 % 2
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ei[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path)<7 and v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])

# Exact finite-domain coverage search. A verified coloring covers every
# same-parity profile above its coordinatewise minimum required lengths.
# Search for an odd-girth-eligible profile outside all such boxes.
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
color = Solver(name='g4',bootstrap_with=clauses)
tset = np.array([sum(1<<c for c in J) for J in it.combinations(C,3)])
tr = {a:i for i,a in enumerate(tset)}
meet = np.array([[(int(a)&int(b)).bit_count() for b in tset] for a in tset])
adj = meet==0
walk = [np.eye(35,dtype=bool)]
for _ in range(10):
    walk.append(walk[-1] @ adj)
assert walk[6].all() and walk[7].all()
req = np.array([np.maximum(2,2*(3-meet)),2*meet+1])
for p in (0,1):
    for l in range(1+p%2,11):  # also check length one separately below
        if l%2==p:
            assert np.array_equal(walk[l],req[p]<=l)
assert np.array_equal(walk[1],req[1]<=1)

bits = (np.arange(4096)[:,None]>>np.arange(12))&1
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
eq = np.vstack([np.ones(4096,dtype=int),bits.T])
rhs = np.array([7]+[3]*12)
uv = np.array(E)
def price(L,D):
    r = linprog(np.zeros(4096),A_ub=D.T,b_ub=L,A_eq=eq,b_eq=rhs,method="highs")
    if not r.success:
        return None,r.message
    ids = np.flatnonzero(r.x>1e-10)
    fs = [Fraction(float(t)).limit_denominator(100000) for t in r.x[ids]]
    h = lcm(*(f.denominator for f in fs))
    n = np.array([int(f*h) for f in fs],dtype=object)
    need = D[ids].T @ n
    if not np.all(eq[:,ids]@n==rhs.astype(object)*h) or not np.all(need<=L.astype(object)*h):
        return None,"rational reconstruction failed"
    return np.array([next(l for l in range(1,11) if l%2==int(le)%2 and l*h>=a)
                     for le,a in zip(L,need)]),"verified"

def compositions(n,k):
    if k==1:
        yield (n,)
    else:
        for i in range(n+1):
            for rest in compositions(n-i,k-1):
                yield (i,)+rest

def cover(flips,seconds,seed):
    P = P0.copy()
    for e in flips:
        P[e] ^= 1
    base = 2-P
    maxstep = np.where(P==1,3,2)
    D = B^P
    # q[e,j] means length >= base[e]+2*j. Lengths beyond 7 odd
    # or 6 even can be truncated: no cycle can then become odd below 9.
    def q(e,j):
        return 3*int(e)+int(j)
    cnf = [[-q(e,j),q(e,j-1)] for e in range(30) for j in range(2,maxstep[e]+1)]
    odd = []
    for c in cycles:
        b = sum(int(base[e]) for e in c)
        if b%2!=1 or b>7:
            continue
        odd.append(c)
        for t in compositions((7-b)//2,len(c)):
            cnf.append([q(e,j+1) for e,j in zip(c,t) if j<maxstep[e]])
    inc = [[] for _ in E]
    for i,c in enumerate(odd):
        for e in c:
            inc[e].append(i)
    rng = np.random.default_rng(seed)
    # First query the actual baseline (or minimally repaired parity flip
    # via the SAT model); use incumbents only as verified cover clauses.
    start = time.monotonic()
    integral = frac = 0
    complete = False
    last = None
    with Solver(name='m22',bootstrap_with=cnf) as search:
        while time.monotonic()-start<seconds:
            search.conf_budget(18000)
            sat = search.solve_limited()
            if sat is None:
                continue
            if not sat:
                complete = True
                break
            pos = {t for t in search.get_model() if t>0}
            L = base+2*np.array([sum(q(e,j) in pos for j in range(1,maxstep[e]+1))
                                 for e in range(30)])
            slack = [sum(int(L[e]) for e in c)-9 for c in odd]
            assert min(slack,default=0)>=0
            for e in rng.permutation(30):
                dec = min([int(L[e]-base[e])]+[slack[i] for i in inc[e]])
                assert dec%2==0
                L[e] -= dec
                for i in inc[e]:
                    slack[i] -= dec
            assumptions = [guard(e,int(l)) for e,l in enumerate(L) if l<=5]
            color.conf_budget(3500)
            a = color.solve_limited(assumptions=assumptions)
            if a:
                pos = {t for t in color.get_model() if t>0}
                sets = np.array([tr[sum(1<<c for c in C if x(v,c) in pos)] for v in range(12)])
                need = req[P,sets[uv[:,0]],sets[uv[:,1]]]
                assert all(walk[l][sets[u],sets[v]] for (u,v),l in zip(E,need))
                integral += 1
            else:
                need,msg = price(L,D)
                if need is None:
                    print("CANDIDATE for exact separation",L.tolist(),"integral solver",a,msg,flush=True)
                    break
                frac += 1
            assert np.all(need<=L) and np.all(need%2==P)
            clause = [-q(e,(int(need[e])-int(base[e]))//2)
                      for e in range(30) if need[e]>base[e]]
            search.add_clause(clause)
            last = len(clause)
    print("flips",flips,"all 30 lengths free; COMPLETE" if complete else "search unresolved",
          "integral boxes",integral,"fractional boxes",frac,"last box guarded coordinates",last,
          "seconds",round(time.monotonic()-start,2),flush=True)

cover([],95,314159)
cover([5],55,271828)
cover([5,7],45,161803)
cover([5,7,8,10,11],40,141421)
color.delete()
```
