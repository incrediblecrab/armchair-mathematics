```python
from itertools import product, combinations
from collections import Counter
import networkx as nx
from pysat.formula import IDPool
from pysat.card import CardEnc
from pysat.solvers import Glucose4

# Extend the SAME parallel-module search to k=3, r=5.
# Let q=#(B->A), h=#(A->B). Internal A arcs number 15-3-q;
# summing A outdegrees gives h>=8+q. The heavy forest gives h<=9.
# Thus its ten labeled endpoints form a tree or a two-component forest,
# including any isolated vertices as components. Opposite arcs are allowed.
def colored_trees(n):
    ans = {}
    graphs = [nx.empty_graph(1)] if n == 1 else nx.nonisomorphic_trees(n)
    for G in graphs:
        base = nx.bipartite.color(G)
        for flip in (0,1):
            c = {v: base[v]^flip for v in G}
            A = sorted(v for v in G if not c[v])
            B = sorted(v for v in G if c[v])
            if max(len(A),len(B)) > 5:
                continue
            def enc(v,p):
                return (c[v],tuple(sorted(enc(w,v) for w in G[v] if w != p)))
            key = min(enc(v,None) for v in G)
            edges = tuple((i,j) for i,a in enumerate(A)
                          for j,b in enumerate(B) if G.has_edge(a,b))
            ans[key] = (len(A),len(B),edges)
    return list(ans.items())

T = {n:colored_trees(n) for n in range(1,11)}
forests = {}
def collect(parts):
    if sum(t[1][0] for t in parts) != 5 or sum(t[1][1] for t in parts) != 5:
        return
    a,b,H = 0,5,[]
    for _,(na,nb,E) in sorted(parts):
        H.extend((a+i,b+j) for i,j in E)
        a,b = a+na,b+nb
    forests[tuple(sorted(t[0] for t in parts))] = tuple(sorted(H))
for t in T[10]:
    collect([t])
for n in range(1,6):
    for x,y in product(T[n],T[10-n]):
        collect([x,y])
cases = sorted(forests.values(), key=lambda H:(len(H),H))
print("balanced heavy forest classes by edge count:",
      dict(Counter(map(len,cases))),flush=True)

# For a heavy-edge separator, all surviving ports must be on the same
# side. Indeed, after <=2 vertex deletions there is an undamaged copy
# other than the marked one. Every port-to-port excursion of a path
# in intact D-S can be simulated in that undamaged copy, avoiding e.
# Moreover a deleted port can be restored: if the ports are on the
# reachable side, delete its entry target instead when on the other
# side; otherwise delete its exit source when on the reachable side.
# Those replacements cannot remove the heavy terminals (tail A, head B).
# Thus a single undeletable hub gives a necessary heavy-cut test at
# BOTH m=4 and m=5, independently of the permutation pairing the ports.
def test(H):
    pool = IDPool()
    var = pool.id
    F = []
    one = var('true')
    F.append([one])
    A,B = range(5),range(5,10)
    arcs = {(i,j):var(('arc',i,j)) for side in (A,B)
            for i in side for j in side if i != j}
    back = {(i,j):var(('arc',i,j)) for i in B for j in A} if len(H)==9 else {}
    arcs.update(back)
    arcs.update(dict.fromkeys(H,one))
    ent = {i:var(('entry',i)) for i in A}
    ext = {i:var(('exit',i)) for i in B}
    def atmost(L,b):
        if b < 0:
            F.append([])
        elif b < len(L):
            F.extend(CardEnc.atmost(list(L),bound=b,vpool=pool).clauses)
    def atleast(L,b):
        atmost([-v for v in L],len(L)-b)
    def exact(L,b):
        atmost(L,b)
        atleast(L,b)
    exact(list(ent.values()),3)
    exact(list(ext.values()),3)
    atmost(list(back.values()),len(H)-8)
    for i in A:
        exact([ent[i]]+[v for (x,y),v in arcs.items() if y==i],3)
        atleast([arcs[i,j] for j in A if i!=j],4-sum(x==i for x,y in H))
    for j in B:
        exact([ext[j]]+[v for (x,y),v in arcs.items() if x==j],3)
        atleast([arcs[i,j] for i in B if i!=j],4-sum(y==j for x,y in H))
    for u,v in H:
        L = [var(('reachable',u,v,i)) for i in range(11)] # hub = 10
        S = [var(('separator',u,v,i)) for i in range(10)]
        F.extend([[L[u]],[-L[v]],[-S[v]]])
        atmost(S,2)
        F.extend([[-L[i],-S[i]] for i in range(10)])
        for (x,y),d in arcs.items():
            if (x,y)!=(u,v):
                F.append([-d,-L[x],L[y],S[y]])
        F.extend([[-d,-L[10],L[i],S[i]] for i,d in ent.items()])
        F.extend([[-d,-L[i],L[10]] for i,d in ext.items()])

    # In a genuinely strong graph, every nonempty local U has at least
    # three external in-neighbors and three external out-neighbors.
    # Port neighbors are distinct on each side, even before pairing them.
    options = [[[] for _ in range(10)] for _ in range(2)]
    for (x,y),d in arcs.items():
        options[0][x].append((y,d))
        options[1][y].append((x,d))
    for direction,P in enumerate((ext,ent)):
        for i,d in P.items():
            options[direction][i].append((10+i,d))
    refinements = 0
    with Glucose4(bootstrap_with=F) as solver:
        while True:
            solver.conf_budget(15000)
            sat = solver.solve_limited()
            if sat is None:
                return "budget",refinements,None
            if not sat:
                return "excluded",refinements,None
            M = {v for v in solver.get_model() if v>0}
            violated = set()
            for opt in options:
                rows = [sum(1<<j for j,d in row if d in M) for row in opt]
                hood = [0]*1024
                for U in range(1,1024):
                    low = U & -U
                    hood[U] = hood[U^low] | rows[low.bit_length()-1]
                    boundary = hood[U] & ~U
                    if boundary.bit_count() >= 3:
                        continue
                    forbidden = boundary | U
                    clause = tuple(sorted({d for i in range(10) if U>>i & 1
                                           for j,d in opt[i] if not forbidden>>j & 1}))
                    violated.add(clause)
            if not violated:
                return "needs_expansion",refinements,(
                    sorted((x,y) for (x,y),d in arcs.items() if d in M),
                    sorted(i for i,d in ent.items() if d in M),
                    sorted(i for i,d in ext.items() if d in M))
            for clause in violated:
                solver.add_clause(list(clause))
            refinements += len(violated)

counts = Counter()
pending = []
for idx,H in enumerate(cases):
    status,nref,model = test(H)
    counts[len(H),status] += 1
    if status != "excluded":
        pending.append(idx)
    if model is not None:
        print("first locally surviving module: class",idx,"H",H,
              "internal arcs, entries, exits",model,flush=True)
        break
    if (idx+1)%50==0:
        print("processed",idx+1,dict(counts),flush=True)
print("final class counts",dict(counts),"unresolved class indices",pending,flush=True)
```
