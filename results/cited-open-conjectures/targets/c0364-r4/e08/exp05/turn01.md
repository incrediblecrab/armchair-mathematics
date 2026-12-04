```python
from collections import Counter, deque
from functools import lru_cache
from fractions import Fraction
from itertools import combinations
from math import lcm
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog

n = 8
V = [(i,j) for j in range(9) for i in range(j+1)]
idx = {v:k for k,v in enumerate(V)}
I = [idx[i,j] for i,j in V if 0 < i < j < n]
R = []
for j in range(1,9):
    for i in range(1,j):
        R.append(((i,j),(i-1,j-1),(i-1,j),(i,j-1)))
        R.append(((i,j-1),(i,j),(i-1,j-1),(i+1,j)))
for j in range(1,8):
    for i in range(1,j+1):
        R.append(((i-1,j),(i,j),(i-1,j-1),(i,j+1)))
D = np.zeros((84,45), dtype=int)
for k,row in enumerate(R):
    for v,s in zip(row,(1,1,-1,-1)):
        D[k,idx[v]] += s
E = D[:,I].copy()
rows = [[(i,int(e)) for i,e in enumerate(row) if e] for row in E]
touch = [[k for k,row in enumerate(rows) if any(i == t for i,s in row)]
         for t in range(21)]
def boundary(l,m,v):
    a = np.zeros(45,dtype=int)
    for i,j in V:
        if i == 0: a[idx[i,j]] = sum(l[:j])
        elif i == j: a[idx[i,j]] = sum(v[:j])
        elif j == n: a[idx[i,j]] = sum(l)+sum(m[:i])
    return a

def points(a, cap=4):
    # Enumerate integral hive heights, using only necessary interval cuts.
    # All heights lie in [0, |nu|]: a height is a lambda prefix plus a tableau count.
    c = (D @ a).tolist()
    B = int(a[-1])
    ans = []
    def visit(lo,hi,initial):
        Q = deque(initial)
        pending = set(initial)
        while Q:
            k = Q.popleft()
            pending.remove(k)
            row = rows[k]
            slack = c[k]
            for t,s in row:
                slack += hi[t] if s == 1 else -lo[t]
            if slack < 0: return
            for t,s in row:
                if hi[t]-lo[t] <= slack: continue
                if s == 1: lo[t] = hi[t]-slack
                else: hi[t] = lo[t]+slack
                for u in touch[t]:
                    if u != k and u not in pending:
                        Q.append(u)
                        pending.add(u)
        t = min((t for t in range(21) if lo[t]<hi[t]),
                key=lambda t:hi[t]-lo[t], default=-1)
        if t < 0:
            b = a.copy()
            b[I] += lo
            assert np.min(D @ b) >= 0
            ans.append(b)
        else:
            for z in range(lo[t],hi[t]+1):
                L,H = lo.copy(),hi.copy()
                L[t] = H[t] = z
                visit(L,H,touch[t])
                if len(ans) >= cap: return
    visit((-a[I]).tolist(),(B-a[I]).tolist(),range(84))
    return ans

S = ((6,4,4,3,3,3,0,0),(6,6,3,3,3,1,1,0),(9,7,7,7,7,3,3,3))
P = sorted(points(boundary(*S)),key=lambda a:tuple(a[I]))
assert len(P)==3 and np.array_equal(P[0]+P[2],2*P[1])
A = P[1]
print("interior order", [V[t] for t in I])
print("seed midpoint", A[I].tolist(), "U", (P[2]-A)[I].tolist(), flush=True)

def pieri(p,q,j):
    # The skew strip has one cell in each of these rows, labelled 1,...,q in order.
    cells = list(range(1,j+1))+list(range(p+1,p+q-j+1))
    return np.array([min(p,b)+sum(r<=b for r in cells[:i]) for i,b in V])
G = {(p,q,j):pieri(p,q,j) for p in range(9) for q in range(9)
     for j in range(max(0,p+q-8),min(p,q)+1)}
assert len(G)==165
assert all(np.min(D@g)>=0 and len(points(g,2))==1 for g in G.values())
def tight(a):
    return sum(1<<int(i) for i in np.flatnonzero(D@a==0))
T = tight(A)
Tg = {k:tight(g) for k,g in G.items()}

def integralize(v):
    f = [Fraction(float(t)).limit_denominator(100000) for t in v]
    L = lcm(*(t.denominator for t in f))
    return np.array([int(t*L) for t in f],dtype=object)
@lru_cache(None)
def rank(mask):
    rr = [i for i in range(84) if mask>>i&1]
    return sp.Matrix(E[rr].tolist()).to_DM().rank() if rr else 0
@lru_cache(None)
def dim(mask):
    rr = [i for i in range(84) if mask>>i&1]
    m = len(rr)
    if not m: return 21
    F = E[rr]
    # The optimum puts z_i=1 on every inequality which can be strict.
    lp = linprog([0]*21+[-1]*m, A_ub=np.c_[-F,np.eye(m)], b_ub=np.zeros(m),
                 bounds=[(None,None)]*21+[(0,1)]*m, method='highs')
    assert lp.success
    x = integralize(lp.x[:21])
    w = integralize(-lp.ineqlin.marginals)
    h = F @ x
    assert min(h)>=0 and min(w)>=0 and not any(w @ F)
    assert all((u>0) != (v>0) for u,v in zip(h,w))
    forced = sum(1<<i for i,v in zip(rr,w) if v>0)
    return 21-rank(forced)

print("seed dimension",dim(T),flush=True)
ok = []
stats = Counter()
for k,g in G.items():
    d = dim(T & Tg[k])
    c = len(points(A+g))
    assert c in (3,4)
    stats[d,c] += 1
    if c==3: ok.append(k)
print("singletons (dimension,min(base,4))",sorted(stats.items()))
print("base-three singleton generators",ok,flush=True)

graph = nx.Graph()
graph.add_nodes_from(ok)
stats = Counter()
for k,l in combinations(ok,2):
    mask = T & Tg[k] & Tg[l]
    d = dim(mask)
    c = len(points(A+G[k]+G[l]))
    assert c in (3,4)
    stats[d,c] += 1
    if c==3: graph.add_edge(k,l)
    if c==3 and d>=3: print("CANDIDATE pair",k,l,d,flush=True)
print("pairs not pruned by a singleton (dimension,min(base,4))",sorted(stats.items()),flush=True)
stats = Counter()
examples = {}
for C in nx.find_cliques(graph):
    mask = T
    for k in C: mask &= Tg[k]
    d = dim(mask)
    lineality = 21-rank(mask)
    stats[len(C),d,lineality] += 1
    examples.setdefault((d,lineality),sorted(C))
print("maximal pair-compatible supports (size,dimension,lineality)",sorted(stats.items()))
print("one maximal support per (dimension,lineality)",sorted(examples.items()),flush=True)
```
