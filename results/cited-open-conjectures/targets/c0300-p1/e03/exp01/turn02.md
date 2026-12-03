```python
from itertools import combinations
from collections import Counter
from time import monotonic
from pysat.solvers import Minisat22
import networkx as nx

# Search all Hamiltonian cores, not just assemblies of tiles. Along a Hamilton
# cycle a degree-two attachment u has both incident edges on the cycle. Thus
# label u=0, its tested neighbor v=1, and the cycle 0,1,...,n-1,0.
def pathsets(lo, hi, k):
    for c in combinations(range(lo, hi-k+2), k):
        yield tuple(x+i for i,x in enumerate(c))

def crosses(e,f):
    a,b = e
    c,d = f
    return a<c<b<d or c<a<d<b

def search(n, seconds):
    start = monotonic()
    a = 3*n//8
    chords = [(i,j) for i in range(1,n) for j in range(i+1,n)
              if 3 <= j-i <= n-3]
    E = {e:i+1 for i,e in enumerate(chords)}
    m = len(E)
    # E=selected; E+m and E+2m select the inside and outside pages.
    pos = list(range(3,n-1))
    T = {p:3*m+i+1 for i,p in enumerate(pos)}
    pairs = [(p,q) for p,q in combinations(pos,2) if q-p != 1]
    stats = Counter()
    with Minisat22() as sat:
        add = sat.add_clause
        for e,h in E.items():
            add([-h,h+m,h+2*m])
            add([-(h+m),h])
            add([-(h+2*m),h])
            add([-(h+m),-(h+2*m)])
            for p in pos:
                if p in e or e == (1,p):
                    add([-T[p],-h])
                # Contract x0. The spokes to p,q become inside chords 0p,0q.
                # Conversely these two chords can be split off 0 inside the disk.
                if crosses((0,p),e):
                    add([-T[p],-(h+m)])
        for e,f in combinations(chords,2):
            h,k = E[e],E[f]
            if e[0] in f or e[1] in f:
                add([-h,-k])
            elif crosses(e,f):
                add([-(h+m),-(k+m)])
                add([-(h+2*m),-(k+2*m)])
        add([h for (i,j),h in E.items() if i == 1])

        def blockers(J):
            return [E[e] for e in combinations(J,2) if e in E]
        # alpha(H)<=a: every cycle-independent (a+1)-set must contain a chord.
        for J in pathsets(1,n-1,a+1):
            add(blockers(J))
            stats["tightness clauses"] += 1
        for K in pathsets(2,n-2,a):
            add(blockers((0,)+K))
            stats["tightness clauses"] += 1
        # No independent a-set of H-S may contain 1. This is exactly the
        # second deletion test. For a tight H, planarity of H+x forces the
        # first test: alpha(H+x)>=a+1, so alpha(H-S)=a.
        for K in pathsets(3,n-1,a-1):
            add(blockers((1,)+K) + [T[p] for p in K if p in T])
            stats["forced-vertex clauses"] += 1

        pending = pairs
        budget = 1000
        while pending and monotonic()-start < seconds:
            todo = []
            for i,(p,q) in enumerate(pending):
                if monotonic()-start >= seconds:
                    todo.extend(pending[i:])
                    break
                sat.conf_budget(budget)
                ans = sat.solve_limited(assumptions=[
                    T[z] if z in (p,q) else -T[z] for z in pos])
                if ans is None:
                    todo.append((p,q))
                elif ans is False:
                    stats["UNSAT attachment pairs"] += 1
                else:
                    model = set(sat.get_model())
                    H = nx.cycle_graph(n)
                    H.add_edges_from(e for e,h in E.items() if h in model)
                    S = (0,p,q)
                    G = H.copy()
                    G.add_edges_from((n,s) for s in S)
                    assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) <= 3
                    assert not any(nx.triangles(G).values())
                    def alpha(delset):
                        F = H.subgraph(set(H)-set(delset))
                        return max(map(len,nx.find_cliques(nx.complement(F))),default=0)
                    vals = (alpha(()), alpha(S), alpha(set(S)|{1}|set(H[1])))
                    A = max(len(I)+(0 in I)+(1 in I)
                            for I in nx.find_cliques(nx.complement(G)))
                    W = n+3
                    assert vals == (a,a,a-2) and 3*W-8*A == 1
                    print("HIT", {"edges_G":sorted(tuple(sorted(e)) for e in G.edges()),
                          "S":S,"x":n,"doubled":(0,1),"alphas":vals,"W":W,"A":A,
                          "D":3*W-8*A}, flush=True)
                    return True
            pending = todo
            budget *= 4
        print("Hamiltonian n =", n, "attachment pairs =", len(pairs),
              dict(stats), "unresolved =", len(pending),
              "first unresolved =", pending[:10], flush=True)
    return False

if not search(24,190):
    search(32,75)
```
