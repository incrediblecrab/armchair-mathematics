```python
import itertools as it
import time
from collections import Counter
import networkx as nx
import numpy as np
from pysat.solvers import Solver

start = time.monotonic()
def edge(a,b): return (min(a,b),max(a,b))
B = nx.icosahedral_graph()
be = sorted(edge(a,b) for a,b in B.edges())
mid = {e:12+i for i,e in enumerate(be)}
M = nx.Graph()
for (a,b),m in mid.items(): M.add_edges_from(((a,m),(b,m)))
for a,b,c in it.combinations(range(12),3):
    if (a,b) in mid and (a,c) in mid and (b,c) in mid:
        x,y,z = mid[a,b],mid[a,c],mid[b,c]
        M.add_edges_from(((x,y),(y,z),(z,x)))
me = sorted(edge(a,b) for a,b in M.edges())
t = (1,5,4,10,7,0,11,2,6,3,9,8)
r = t+tuple(mid[edge(t[a],t[b])] for a,b in be)
orbs = sorted({tuple(sorted((e,edge(r[e[0]],r[e[1]]),
                            edge(r[r[e[0]]],r[r[e[1]]])))) for e in me})
mask = 0x4626e9d695
H = nx.Graph()
H.add_nodes_from(range(42))
H.add_edges_from(e for i,o in enumerate(orbs) if mask>>i&1 for e in o)
miss = [e for e in me if not H.has_edge(*e)]
w = np.array([2,2,2,2,2,2,1,2,1,2,2,1,1,1,1,1,2,1,1,1,2,2,2,0,2,2,2,2,
              2,1,0,2,2,2,1,2,2,2,0,2,2,2],dtype=np.int16)
assert len(miss)==60 and len(orbs)==40 and nx.check_planarity(M)[0]
J = list(nx.find_cliques(nx.complement(H)))
X = np.zeros((len(J),42),dtype=np.int16)
for j,I in enumerate(J): X[j,I]=w[I]
T = X.sum(axis=1,dtype=np.int16)
A = int(T.max())
assert (int(w.sum()),A)==(66,29)
loss = [X[:,a]+X[:,b] for a,b in miss]
single = [int((T-z).max()) for z in loss]

# D[2u+p,2v+q] is distance in the parity double cover. A path
# contributes two undirected weighted links there, with fresh interiors.
D = np.full((84,84),1000,dtype=np.int16)
cover = nx.Graph()
cover.add_nodes_from(range(84))
for a,b in H.edges():
    for p in (0,1): cover.add_edge(2*a+p,2*b+1-p)
for u,ds in nx.all_pairs_shortest_path_length(cover):
    for v,d in ds.items(): D[u,v]=d
og = int(D[range(0,84,2),range(1,84,2)].min())
assert og==9
def add(F,a,b,L):
    for p in (0,1):
        x,y = 2*a+p,2*b+(p^(L&1))
        F = np.minimum(F,np.minimum(F[:,x,None]+L+F[y,None,:],
                                     F[:,y,None]+L+F[x,None,:]))
    return F
def legal(F,a,b,L):
    return int(F[2*a,2*b+1-(L&1)])+L>=9

screen = Counter()
for i,(a,b) in enumerate(miss):
    F = add(D,a,b,2)
    for j in range(i+1,len(miss)):
        c,d = miss[j]
        residual = T-loss[i]-loss[j]
        for v in set((a,b)).intersection((c,d)): residual += X[:,v]
        joint = int(residual.max())
        aplus = max(A,1+single[i],1+single[j],2+joint)
        ok = legal(D,a,b,2) and legal(F,c,d,2)
        screen[ok,aplus]+=1
        if ok and 3*68>7*aplus:
            print("COUNTEREXAMPLE:",miss[i],miss[j],single[i],single[j],
                  joint,aplus,"seed mask",hex(mask),"weights",w.tolist(),flush=True)
print("seed: maximal sets, W,A,og",len(J),int(w.sum()),A,og,
      "single deletion optima",sorted(Counter(single).items()),
      "admissible single length-2 deletion optima",
      sorted(Counter(single[i] for i,(a,b) in enumerate(miss) if legal(D,a,b,2)).items()),
      "double length-2 (odd-girth passes, exact A): counts",sorted(screen.items()),flush=True)
del X,T,loss,J

# Any constraint implied by an existing same-parity walk no longer than
# the path is automatic for every seed coloring; do not send it to SAT.
opts = [(i,a,b,L) for i,(a,b) in enumerate(miss) for L in range(2,6) if legal(D,a,b,L)]
n = len(opts)
orig,aa,bb,ll = np.array(opts,dtype=int).T
eff = np.array([D[2*a,2*b+(L&1)]>L for _,a,b,L in opts],dtype=bool)
one = [(i,) for i in range(n) if eff[i]]
pairs,groups = [],[]
counts = [0,n,0,0]
for i,(ei,a,b,L) in enumerate(opts):
    F = add(D,a,b,L)
    allowed2 = np.flatnonzero((orig>ei)&(F[2*aa,2*bb+1-(ll&1)]+ll>=9))
    counts[2] += len(allowed2)
    for j0 in allowed2:
        j = int(j0)
        ej,c,d,Lj = opts[j]
        if eff[i] and eff[j]: pairs.append((i,j))
        F2 = add(F,c,d,Lj)
        sel = (orig>ej)&(F2[2*aa,2*bb+1-(ll&1)]+ll>=9)
        counts[3] += int(np.count_nonzero(sel))
        if eff[i] and eff[j]:
            ks = np.flatnonzero(sel&eff)
            if len(ks): groups.append((i,j,ks.tolist()))
print("admissible repaired graphs, one/two/three",counts[1:],
      "singletons by (length,effective)",sorted(Counter((z[3],bool(e)) for z,e in zip(opts,eff)).items()),
      "all-effective cores",[len(one),len(pairs),sum(len(ks) for _,_,ks in groups)],flush=True)

# Seven independent sets, each of mass 1. No rotational restrictions.
# A satisfying coloring certifies every repair whose endpoint inequalities
# it satisfies, not just the repair supplied as assumptions.
S = Solver(name='g4')
def x(v,c): return 1+7*v+c
for v in H:
    xs = [x(v,c) for c in range(7)]
    for q in it.combinations(xs,4): S.add_clause([-z for z in q])
    for q in it.combinations(xs,5): S.add_clause(list(q))
for a,b in H.edges():
    for c in range(7): S.add_clause([-x(a,c),-x(b,c)])
a,b = next(iter(H.edges()))
for c in range(3): S.add_clause([x(a,c)])
for c in range(3,6): S.add_clause([x(b,c)])
nextid = 295
over = {}
gate = {}
for i in np.flatnonzero(eff):
    ei,a,b,L = opts[i]
    if ei not in over:
        ys = list(range(nextid,nextid+7)); nextid+=7
        over[ei]=ys
        for c,y in enumerate(ys):
            u,v=x(a,c),x(b,c)
            S.add_clause([-y,u]); S.add_clause([-y,v]); S.add_clause([y,-u,-v])
    ys = over[ei]
    g=nextid; nextid+=1; gate[i]=g
    if L%2:
        for q in it.combinations(ys,L//2+1): S.add_clause([-g]+[-z for z in q])
    else:
        for q in it.combinations(ys,7-(3-L//2)+1): S.add_clause([-g]+list(q))
hits = [0]*n
colorings = []
def save():
    model = set(y for y in S.get_model() if y>0)
    cs = [sum(1<<c for c in range(7) if x(v,c) in model) for v in range(42)]
    assert all(v.bit_count()==3 for v in cs) and not any(cs[a]&cs[b] for a,b in H.edges())
    tag = 1<<len(colorings)
    colorings.append(cs)
    for i,(_,a,b,L) in enumerate(opts):
        h = (cs[a]&cs[b]).bit_count()
        extends = h<=L//2 if L%2 else 3-h<=L//2
        if extends: hits[i] |= tag
        else: assert eff[i]
assert S.solve()
save()
print("first exact seed coloring (palette bitmasks)",colorings[0],flush=True)

results = Counter()
fail = []
timeouts = []
expired = False
def test(g):
    global expired
    if time.monotonic()-start>258:
        expired=True
        return
    together=hits[g[0]]
    for i in g[1:]: together &= hits[i]
    if together:
        results[len(g),"cached witness"]+=1
        return
    S.conf_budget(18000)
    out = S.solve_limited(assumptions=[gate[i] for i in g])
    if out:
        save()
        assert all(hits[i]>>(len(colorings)-1)&1 for i in g)
        results[len(g),"new witness"]+=1
    elif out is False:
        results[len(g),"integral UNSAT"]+=1
        if len(fail)<30: fail.append(tuple(opts[i][1:] for i in g))
    else:
        results[len(g),"undecided"]+=1
        if len(timeouts)<15: timeouts.append(tuple(opts[i][1:] for i in g))
for g in it.chain(one,pairs,((i,j,k) for i,j,ks in groups for k in ks)):
    test(g)
    if expired: break
print("SAT exact-witness coverage",sorted(results.items()),"colorings",len(colorings),
      "time cap",expired,"seconds",round(time.monotonic()-start,1),
      "integral failures",fail,"undecided examples",timeouts,flush=True)
S.delete()
```
