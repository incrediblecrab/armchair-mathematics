```python
import time, threading
from itertools import combinations
from collections import Counter
from fractions import Fraction
from functools import reduce
from math import lcm
import numpy as np
import networkx as nx
from scipy.optimize import linprog
from pysat.solvers import Glucose4

G = nx.Graph()
for i in range(3):
    j = (i+1)%3
    G.add_edges_from([(i,j),(i+3,j+3),(i,i+3)])
    G.add_edges_from((6+i,v) for v in (i,j,i+3,j+3))
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e:i for i,e in enumerate(E)}
cycles = []
def visit(P):
    u = P[-1]
    if len(P)>=3 and G.has_edge(P[0],u) and P[1]<u:
        cycles.append(tuple(idx[tuple(sorted(e))] for e in zip(P,P[1:]+P[:1])))
    for v in G[u]:
        if v>P[0] and v not in P:
            visit(P+[v])
for u in range(9): visit([u])
def induced(C):
    V = set(v for i in C for v in E[i])
    return len(G.subgraph(V).edges)==len(C)
short = [C for C in cycles if induced(C)]
cuts = np.array([[((m>>u)^(m>>v))&1 for u,v in E] for m in range(256)],dtype=int)

# Exact unary SAT encoding. T(s) means "at least s of these literals".
solver=Glucose4()
nv=1
solver.add_clause([1])
def fresh():
    global nv
    nv+=1
    return nv
def add(*xs):
    if 1 in xs: return
    solver.add_clause([x for x in xs if x!=-1])
U=[[fresh() for _ in range(4)] for e in E]  # q >= 2,...,5
for row in U:
    for a,b in zip(row,row[1:]): add(a,-b)
def thresholds(lits,cap):
    T=[1]+[-1]*cap
    for v in lits:
        R=[1]
        for j in range(1,cap+1):
            a,b=T[j],T[j-1]
            if b==-1: R.append(-1); continue
            if a==-1 and b==1: R.append(v); continue
            z=fresh()
            # z <=> a or (b and v)
            add(-a,z); add(-b,-v,z); add(-z,a,b); add(-z,a,v)
            R.append(z)
        T=R
    return T
bad=[[U[i][-1] for i,d in enumerate(cut) if not d] for cut in cuts]
checks=[]
for C in short:
    n=len(C)
    for f in range(1,n+1,2):
        for J in combinations(range(n),f):
            F=np.array([i in J for i in range(n)],dtype=int)
            base=2*n-f
            # Odd route length at level 4 is base + 2*t.
            # At level 3 after subtracting d, it is shorter by 2*s,
            # s = Hamming distance between d on C and F.
            mismatch=np.count_nonzero(cuts[:,C]!=F,axis=1)
            assert all(mismatch%2==1)
            need=(11-base)//2
            levels=(9+2*mismatch-base)//2
            T=thresholds([(-x if b else x) for i,b in zip(C,F) for x in U[i]],max(need,int(levels.max())))
            if need>0: add(T[need])
            for m in np.flatnonzero(levels>need):
                bad[m].append(-T[levels[m]])
            checks.append((C,F,base,mismatch))
for row in bad: add(*row)
print("zero-residual-allowed cut irreducibility CNF:",nv,solver.nof_clauses(),flush=True)

bits=np.array([[(m>>v)&1 for m in range(512)] for v in range(9)])
R=np.array([bits[u]*bits[v] for u,v in E])
B=np.vstack([np.ones(512,dtype=int),bits])
def palette(q):
    rhs=np.r_[5-q,q-4]
    lp=linprog(np.zeros(512),A_ub=np.vstack([R,-R]),b_ub=rhs,
               A_eq=B,b_eq=[9]+[4]*9,bounds=(0,None),method="highs-ds")
    if not lp.success: return ("LP not certified feasible",lp.message)
    w={i:Fraction(float(v)).limit_denominator(10**7) for i,v in enumerate(lp.x) if v>1e-10}
    d=reduce(lcm,(v.denominator for v in w.values()),1)
    w={i:int(v*d) for i,v in w.items()}
    y=np.array([w.get(i,0) for i in range(512)],dtype=object)
    assert list(B@y)==[9*d]+[4*d]*9
    assert all((4-q)*d<=R@y) and all(R@y<=(5-q)*d)
    return (d,sorted(w.items()))

def limited(assumptions,seconds):
    timer=threading.Timer(seconds,solver.interrupt)
    timer.start()
    try: return solver.solve_limited(assumptions=assumptions,expect_interrupt=True)
    finally:
        timer.cancel(); solver.clear_interrupt()

# Seek genuinely harder points than first-turn circle examples: even cuts
# crossing a label 1 (contractible residual 0) are now allowed as lifts.
# Exhaust small signed-extremal face types up to automorphisms, with a
# time budget; SAT models and reported colorings are rechecked directly.
autos=[]
for h in nx.algorithms.isomorphism.GraphMatcher(G,G).isomorphisms_iter():
    autos.append(tuple(idx[tuple(sorted((h[u],h[v])))] for u,v in E))
seen=set(); faces=[]
for C in sorted(cycles,key=lambda c:(len(c),c)):
    n=len(C)
    for f in range(1,n+1,2):
        if 2*n-f<11: continue
        for J in combinations(range(n),f):
            P=tuple(sorted(C[j] for j in J)); N=tuple(sorted(set(C)-set(P)))
            if (P,N) in seen: continue
            for h in autos: seen.add((tuple(sorted(h[i] for i in P)),tuple(sorted(h[i] for i in N))))
            faces.append((P,N))
print("face orbits",len(faces),"by type",sorted(Counter((len(P)+len(N),len(P)) for P,N in faces).items()),flush=True)
rng=np.random.default_rng(20261204)
faces=[faces[i] for i in rng.permutation(len(faces))]
stats=Counter(); models=0; start=time.monotonic()
for P,N in faces:
    if time.monotonic()-start>175 or models>=60: break
    a=[U[i][-1] for i in P]+[-U[i][0] for i in N]
    res=limited(a,1.0)
    stats[len(P)+len(N),len(P),str(res)]+=1
    if res is not True: continue
    model=set(solver.get_model())
    q=np.array([1+sum(x in model for x in row) for row in U],dtype=int)
    viable=np.all(q-cuts<=4,axis=1)
    for C,F,base,mis in checks:
        route=int(np.where(F,11-2*q[list(C)],2*q[list(C)]).sum())
        assert route>=11
        viable &= route>=9+2*mis
    assert not viable.any()
    # Box support + even cut parity suffices for strict separation.
    assert sum(q[list(P)])-sum(q[list(N)])==5*len(P)-len(N)
    assert max(np.sum(cuts[:,P],axis=1)-np.sum(cuts[:,N],axis=1))==len(P)-1
    cert=palette(q)
    models+=1
    if models<=4 or not isinstance(cert[0],int):
        print("outside irreducible",''.join(map(str,q)),"P,N",P,N,"exact unrestricted palette",cert,flush=True)
    if not isinstance(cert[0],int): break
print("face tests by (length, positives, SAT status):",sorted(stats.items()),"models",models,flush=True)
```


