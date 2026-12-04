```python
import os
for k in ("OMP_NUM_THREADS", "OPENBLAS_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"

import itertools as it
import time
from fractions import Fraction
from math import lcm
import networkx as nx
import numpy as np
from pysat.card import ITotalizer
from pysat.solvers import Solver
from scipy.optimize import linprog

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
ix = {e:i for i,e in enumerate(E)}
L0 = (2,4,3,1,5,7,7,1,1,5,1,1,7,5,3,4,4,7,1,5,1,1,1,5,3,5,1,1,1,3)
P = [l%2 for l in L0]
F = {5,7,8,10,11}
U = {e for e,l in enumerate(L0) if l==1}
cycles = []
def dfs(s,path):
    for v in G[path[-1]]:
        if v==s and len(path)>=3 and path[1]<path[-1]:
            cycles.append(tuple(ix[tuple(sorted(e))] for e in zip(path,path[1:]+[s])))
        elif len(path)<7 and v>s and v not in path:
            dfs(s,path+[v])
for s in G:
    dfs(s,[s])

# One SAT instance for all 32 parity patterns on the two adjacent faces.
# The seven values 1,...,7 suffice: 8,10 reduce to 6 and 9 reduces
# to 7, without creating an odd cycle shorter than 9.
dom = [tuple(l for l in range(1,8) if e in F or l%2==P[e]) for e in range(30)]
n = 0
def var():
    global n
    n += 1
    return n
y = [{l:var() for l in d} for d in dom]
cnf = []
for t in y:
    cnf.append(list(t.values()))
    cnf.extend([[-a,-b] for a,b in it.combinations(t.values(),2)])
true = var()
cnf.append([true])
cache = {}
def test(e,ls):
    key = e,tuple(l for l in dom[e] if l in ls)
    if key not in cache:
        t = key[1]
        if not t:
            b = -true
        elif len(t)==len(dom[e]):
            b = true
        elif len(t)==1:
            b = y[e][t[0]]
        else:
            b = var()
            cnf.extend([[-y[e][l], b if l in t else -b] for l in dom[e]])
        cache[key] = b
    return cache[key]

# Exclude exactly the core cycles of total length 3,5,7. Group equal
# parity shorter choices into the same exclusion whenever possible.
def compositions(s,k):
    if k==1:
        yield (s,)
    else:
        for i in range(s+1):
            for a in compositions(s-i,k-1):
                yield (i,)+a
for c in cycles:
    for pp in it.product(*[sorted({l%2 for l in dom[e]}) for e in c]):
        b = tuple(2-p for p in pp)
        g = sum(b)
        if g>7 or g%2==0:
            continue
        for tt in compositions((7-g)//2,len(c)):
            cnf.append([-test(e,{l for l in dom[e] if l%2==p and l<=v+2*t})
                        for e,p,v,t in zip(c,pp,b,tt)])

T = [sum(1<<c for c in j) for j in it.combinations(range(7),3)]
adj = np.array([[(s&t)==0 for t in T] for s in T],dtype=bool)
walk = [np.eye(35,dtype=bool)]
for i in range(10):
    walk.append(walk[-1] @ adj)
assert walk[6].all() and walk[7].all()
R = [(a,b,(a&b).bit_count()) for a in T for b in T]
for l in range(1,11):
    truth = [(r<=l//2 if l%2 else 3-r<=l//2) for _,_,r in R]
    assert np.array_equal(walk[l],np.reshape(truth,(35,35)))
bad = [[test(e,{l for l in dom[e] if (r>l//2 if l%2 else 3-r>l//2)})
        for r in range(4)] for e in range(30)]
fix = [test(e,{l for l in dom[e] if l%2==P[e]}) for e in sorted(F)]

# The radius counts only NEW unit edges. All old unit edges may be
# lengthened, and every nonunit length is otherwise free globally.
new = [y[e][1] for e in range(30) if e not in U and 1 in y[e]]
tot = ITotalizer(lits=new,ubound=len(new),top_id=n)
search = Solver(name='g4',bootstrap_with=cnf+tot.cnf.clauses)
search.set_phases([y[e][min(dom[e])] for e in range(30)])

C = range(7)
def x(v,c):
    return 7*v+c+1
def guard(e,l):
    return 85+5*e+l-1
clauses = [[x(0,c)] for c in range(3)]
for v in G:
    clauses.extend([[-x(v,c) for c in j] for j in it.combinations(C,4)])
    clauses.extend([[x(v,c) for c in j] for j in it.combinations(C,5)])
for e,(u,v) in enumerate(E):
    for l in range(1,6):
        for j in it.combinations(C,l//2+1):
            clauses.append([-guard(e,l)]+[-x(u,c) for c in j]+
                           [(-1 if l%2 else 1)*x(v,c) for c in j])
color = Solver(name='g4',bootstrap_with=clauses)

bits = (np.arange(4096)[:,None]>>np.arange(12))&1
B = np.column_stack([bits[:,u]^bits[:,v] for u,v in E])
eq = np.vstack([np.ones(4096,dtype=int),bits.T])
rhs = np.array([7]+[3]*12)
def frac(L):
    D = B ^ (np.array(L)%2)
    res = linprog(np.zeros(4096),A_ub=D.T,b_ub=L,A_eq=eq,b_eq=rhs,method='highs')
    if not res.success:
        return None,res.message
    ids = np.flatnonzero(res.x>1e-10)
    fs = [Fraction(float(t)).limit_denominator(100000) for t in res.x[ids]]
    h = lcm(*(f.denominator for f in fs))
    a = np.array([int(f*h) for f in fs],dtype=object)
    if not all(eq[:,ids]@a==rhs.astype(object)*h) or not all(D[ids].T@a<=np.array(L,dtype=object)*h):
        return None,"unverified LP"
    # Independent parity changes: a mask mass law valid on one side
    # requires complementary disagreement mass on the other side.
    sums = B[ids].T @ a
    clause = []
    for e in range(30):
        for l in dom[e]:
            if (7*h-sums[e] if l%2 else sums[e])>l*h:
                clause.append(y[e][l])
    return clause,"exact"

boxes = [0,0]
def sweep(label,extra,seconds):
    start = time.monotonic()
    for r in range(len(new)+1):
        a = extra+([-tot.rhs[r]] if r<len(new) else [])
        begin = tuple(boxes)
        while time.monotonic()-start<seconds:
            search.conf_budget(10000)
            ok = search.solve_limited(assumptions=a)
            if ok is None:
                continue
            if not ok:
                print(label,"COMPLETE through",r,"new unit edges; additional integral/fractional boxes",
                      [v-w for v,w in zip(boxes,begin)],"seconds",round(time.monotonic()-start,2),flush=True)
                break
            pos = {v for v in search.get_model() if v>0}
            L = [next(l for l in dom[e] if y[e][l] in pos) for e in range(30)]
            assert sum(L[e]==1 for e in range(30) if e not in U)<=r
            color.conf_budget(2200)
            ans = color.solve_limited(assumptions=[guard(e,l) for e,l in enumerate(L) if l<=5])
            if ans:
                pos = {v for v in color.get_model() if v>0}
                sets = [sum(1<<c for c in C if x(v,c) in pos) for v in range(12)]
                assert all(s.bit_count()==3 for s in sets)
                overlaps = [(sets[u]&sets[v]).bit_count() for u,v in E]
                assert all(t<=l//2 if l%2 else 3-t<=l//2 for t,l in zip(overlaps,L))
                clause = [bad[e][t] for e,t in enumerate(overlaps) if bad[e][t]!=-true]
                boxes[0] += 1
            else:
                clause,msg = frac(L)
                if clause is None:
                    print("PROFILE FOR EXACT SEPARATION",L,"SAT",ans,msg,flush=True)
                    return False
                boxes[1] += 1
            search.add_clause(clause)
        else:
            print(label,"unresolved radius",r,"cumulative boxes",boxes,
                  "seconds",round(time.monotonic()-start,2),flush=True)
            return True
    return True

print("old unit edges",sorted(U),"potential new unit edges",len(new),"core-cycle clauses included",
      "SAT variables",tot.top_id,"initial clauses",len(cnf)+len(tot.cnf.clauses),flush=True)
if sweep("fixed parities",fix,95):
    sweep("32 adjacent-face parities",[],155)
color.delete()
search.delete()
tot.delete()
```
