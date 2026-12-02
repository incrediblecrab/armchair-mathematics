```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx
from pysat.solvers import Glucose4

# Test whether the small side absorbs even an arbitrary colored host fragment,
# without needing a coloring of the original cubic host or the order-44 files.
def edge(a,b):
    return min(a,b),max(a,b)

P = nx.petersen_graph()
sides = [("P",P)]
for f in [(2,3),(3,8)]:
    A = P.copy()
    A.remove_nodes_from([0,1])
    B = nx.relabel_nodes(P,{i:i+10 for i in P})
    B.remove_edges_from([(10,11),(10+f[0],10+f[1])])
    G = nx.compose(A,B)
    G.add_edges_from([(4,10),(5,11),(2,10+f[0]),(6,10+f[1])])
    assert len(G)==18 and all(d==3 for _,d in G.degree())
    sides.append((str(f),G))
assert not nx.is_isomorphic(sides[1][1],sides[2][1])

def canonical(C):
    seen = list(dict.fromkeys(C))
    order = [c for c in seen if c<2]
    strong = [c for c in seen if c>=2]
    return tuple(order.index(c) if c<2 else 2+strong.index(c) for c in C)

multiplicity = Counter(canonical(C) for C in product(range(6),repeat=3))
mask = lambda colors: sum(1<<(c-2) for c in colors)
pairs = {c:[mask(p) for p in combinations(range(2,6),2) if c not in p] for c in range(6)}

def audit(G,v):
    roots = sorted(G[v])
    S = G.copy()
    S.remove_node(v)
    inside = sorted(edge(a,b) for a,b in S.edges())
    stubs = [edge(r,-1-i) for i,r in enumerate(roots)]
    S.add_edges_from(stubs)
    E = inside+stubs
    I = {e:i for i,e in enumerate(E)}
    incident = [[I[e] for e in inside if r in e] for r in roots]
    def var(i,c):
        return 1+6*i+c
    sat = Glucose4()
    for i in range(len(E)):
        X = [var(i,c) for c in range(6)]
        sat.add_clause(X)
        for x,y in combinations(X,2):
            sat.add_clause([-x,-y])
    L = nx.line_graph(S)
    for e,ds in nx.all_pairs_shortest_path_length(L,cutoff=2):
        i = I[edge(*e)]
        for f,d in ds.items():
            j = I[edge(*f)]
            if i<j:
                for c in range(0 if d==1 else 2,6):
                    sat.add_clause([-var(i,c),-var(j,c)])

    stats = Counter()
    first_failure = None
    for C,weight in sorted(multiplicity.items()):
        fixed = [var(I[e],c) for e,c in zip(stubs,C)]
        sym = []
        for perm in permutations(range(2,6)):
            if all(c<2 or perm[c-2]==c for c in C):
                sym.append([mask(perm[i] for i in range(4) if m&(1<<i)) for m in range(16)])
        witnesses, failures = set(),set()
        for F in product(*(pairs[c] for c in C)):
            if any(not any(a&b for a,b in zip(W,F)) for W in witnesses):
                ok = True
            elif F in failures:
                ok = False
            else:
                stats["solver calls"] += 1
                assumptions = fixed+[-var(i,c) for ids,m in zip(incident,F) for i in ids
                                      for c in range(2,6) if m&(1<<(c-2))]
                ok = sat.solve(assumptions=assumptions)
                if ok:
                    M = set(sat.get_model())
                    col = [next(c for c in range(6) if var(i,c) in M) for i in range(len(E))]
                    assert tuple(col[I[e]] for e in stubs)==C
                    for c in range(6):
                        chosen = [e for i,e in enumerate(E) if col[i]==c]
                        V = {x for e in chosen for x in e}
                        assert len(V)==2*len(chosen)
                        if c>=2:
                            assert S.subgraph(V).number_of_edges()==len(chosen)
                    W = tuple(mask({col[i] for i in ids if col[i]>=2}) for ids in incident)
                    assert not any(a&b for a,b in zip(W,F))
                    witnesses.update(tuple(t[m] for m in W) for t in sym)
                else:
                    failures.update(tuple(t[m] for m in F) for t in sym)
            stats["covered" if ok else "uncovered"] += weight
            if not ok and first_failure is None:
                first_failure = (v,roots,C,F)
    sat.delete()
    assert stats["covered"]+stats["uncovered"]==24**3
    return stats,first_failure

for name,G in sides:
    autos = list(nx.isomorphism.GraphMatcher(G,G).isomorphisms_iter())
    unseen = set(G)
    totals = Counter()
    results = []
    first = None
    while unseen:
        v = min(unseen)
        orb = {m[v] for m in autos}
        unseen -= orb
        stats,miss = audit(G,v)
        for k in ("covered","uncovered"):
            totals[k] += len(orb)*stats[k]
        totals["solver calls on reps"] += stats["solver calls"]
        results.append((v,len(orb),stats["uncovered"]))
        if first is None:
            first = miss
    print(name,"(vertex rep, orbit size, uncovered out of 13824):",results,
          "labeled totals:",dict(totals),"first missed profile, if any:",first,flush=True)
print("Original-star lemma coverage of order-44 joins (using colorability of the 31 bases in the log):",
      [31*44*len(G)*6 for _,G in sides])
```
