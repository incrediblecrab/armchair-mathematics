```python
from itertools import combinations
from fractions import Fraction
from math import lcm, gcd
from functools import reduce
from collections import Counter, deque
import numpy as np
import networkx as nx
import sympy as sp
from scipy.optimize import linprog

V = [(i,j) for j in range(9) for i in range(j+1)]
ix = {v:k for k,v in enumerate(V)}
I = [ix[i,j] for i,j in V if 0<i<j<8]
R = []
for j in range(1,9):
    for i in range(1,j):
        R += [((i,j),(i-1,j-1),(i-1,j),(i,j-1)),
              ((i,j-1),(i,j),(i-1,j-1),(i+1,j))]
for j in range(1,8):
    for i in range(1,j+1):
        R.append(((i-1,j),(i,j),(i-1,j-1),(i,j+1)))
D = np.zeros((84,45),dtype=int)
for k,row in enumerate(R):
    for v,s in zip(row,(1,1,-1,-1)): D[k,ix[v]] += s
E = D[:,I]
L = (6,4,4,3,3,3,0,0)
M = (6,6,3,3,3,1,1,0)
N = (9,7,7,7,7,3,3,3)
A = np.array([sum(L[:j]) if i==0 else sum(N[:j]) if i==j else
              sum(L)+sum(M[:i]) if j==8 else 0 for i,j in V])
A[I] = [14,18,21,22,25,28,25,29,32,35,28,32,35,38,40,29,34,37,40,42,43]
U = np.zeros(45,dtype=int)
U[I] = [1,1,1,1,1,1,1,1,1,1,1,1,1,1,0,0,1,1,1,0,0]
du = D@U
print("DU multiplicities", sorted(Counter(map(int,du)).items()))
rows = [[(i,int(e)) for i,e in enumerate(row) if e] for row in E]
touch = [[k for k,row in enumerate(rows) if any(i==t for i,_ in row)] for t in range(21)]
def capped(a):
    c = (D@a).tolist()
    def dfs(lo,hi,initial):
        Q = deque(initial)
        pending = set(initial)
        while Q:
            k = Q.popleft()
            pending.remove(k)
            row = rows[k]
            slack = c[k]+sum(hi[t] if s==1 else -lo[t] for t,s in row)
            if slack<0: return 0
            for t,s in row:
                if hi[t]-lo[t]<=slack: continue
                if s==1: lo[t]=hi[t]-slack
                else: hi[t]=lo[t]+slack
                for u in touch[t]:
                    if u!=k and u not in pending:
                        Q.append(u)
                        pending.add(u)
        t = min((t for t in range(21) if hi[t]>lo[t]),key=lambda t:hi[t]-lo[t],default=-1)
        if t<0:
            assert min(c+E@lo)>=0
            return 1
        total = 0
        for z in range(lo[t],hi[t]+1):
            l,h = lo.copy(),hi.copy()
            l[t]=h[t]=z
            total += dfs(l,h,touch[t])
            if total>=4: return 4
        return total
    return dfs((-a[I]).tolist(),(a[-1]-a[I]).tolist(),range(84))
G = {}
for p in range(9):
    for q in range(9):
        for j in range(max(0,p+q-8),min(p,q)+1):
            cells = list(range(1,j+1))+list(range(p+1,p+q-j+1))
            G[100*p+10*q+j] = np.array([min(p,b)+sum(r<=b for r in cells[:i]) for i,b in V])
ok = {k for k,g in G.items() if capped(A+g)==3}
graph = nx.Graph()
graph.add_nodes_from(ok)
bad = []
for k,l in combinations(sorted(ok),2):
    if capped(A+G[k]+G[l])==3: graph.add_edge(k,l)
    else: bad.append((k,l))
print("forbidden pairs among survivors",bad,flush=True)
cliques = sorted((frozenset(c) for c in nx.find_cliques(graph)),key=lambda c:sorted(ok-c))
s0 = D@A
sG = {k:D@g for k,g in G.items()}
assert all(min(s)>=0 for s in sG.values())
def interval(s):
    return (max(Fraction(-int(x),int(y)) for x,y in zip(s,du) if y>0),
            min(Fraction(-int(x),int(y)) for x,y in zip(s,du) if y<0))
def certificate(s):
    rr = np.flatnonzero(s==0)
    F = E[rr]
    m = len(rr)
    res = linprog([0]*21+[-1]*m,A_ub=np.c_[-F,np.eye(m)],b_ub=np.zeros(m),
                  bounds=[(None,None)]*21+[(0,1)]*m,method='highs')
    assert res.success
    v = [Fraction(float(t)).limit_denominator(10000) for t in -res.ineqlin.marginals]
    mult = lcm(*(t.denominator for t in v))
    w = [int(t*mult) for t in v]
    div = reduce(gcd,w)
    w = np.array([t//div for t in w],dtype=object)
    assert min(w)>=0 and not any(w@F)
    supp = np.array([i for i,t in enumerate(w) if t>0],dtype=int)
    rank = sp.Matrix(F[supp].tolist()).to_DM().rank()
    assert rank==20 and not any(F@U[I])
    return [(int(rr[i]),w[i]) for i in supp]
for C in cliques:
    s = s0+sum((sG[k] for k in C))
    print("clique omitted",sorted(ok-C),"interval with unit multiplicities",interval(s))
    print("rank-20 nonnegative dependence (zero-based row,weight)",certificate(s),flush=True)

# On the certified line every lattice point has integer parameter, since U is primitive.
# Check whether the endpoint blockers characterize base three without any multiplicity cutoff.
print("nonzero DU absolute values", sorted(set(abs(int(y)) for y in du if y)))
if max(abs(du))==1:
    plus = np.flatnonzero((du==-1)&(s0==1))
    minus = np.flatnonzero((du==1)&(s0==1))
    maximal = set()
    for C in cliques:
        for i in plus:
            for j in minus:
                maximal.add(frozenset(k for k in C if sG[k][i]==0 and sG[k][j]==0))
    maximal = sorted([C for C in maximal if not any(C<B for B in maximal)],
                     key=lambda C:sorted(ok-C))
    print("maximal base-three supports, given as omitted from ok:",[sorted(ok-C) for C in maximal])
    # Count the union of powersets by inclusion-exclusion, coalescing intersections.
    def union_size(family):
        coef=Counter()
        for C in family:
            change=Counter({C:1})
            for B,t in coef.items(): change[B&C]-=t
            coef.update(change)
        return sum(t*(1<<len(C)) for C,t in coef.items())
    print("base-three labelled supports (including empty); all, p*q>0, 1<=p,q<=7:",
          [union_size([C&sel for C in maximal]) for sel in
           (ok,{k for k in ok if k//100 and (k//10)%10},
            {k for k in ok if 1<=k//100<=7 and 1<=(k//10)%10<=7})],flush=True)
```
