```python
from itertools import combinations, permutations, product
from collections import Counter
import networkx as nx

# Independently count the Petersen fibers in the two exceptional cases.
# No SAT solver, fixed factor, or prescribed coloring of internal edges.
P = nx.petersen_graph()
H = P.copy()
H.remove_nodes_from((0, 1))
R = (4, 5, 2, 6)
leaf = dict(zip(R, range(10, 14)))
H.add_edges_from(leaf.items())
canon = lambda e: tuple(sorted(e))
E = sorted(map(canon, H.edges))
I = [e for e in E if e[1] < 10]
stub = {r:canon((r, leaf[r])) for r in R}
L = nx.line_graph(H)
dist = {(canon(e), canon(f)):d
        for e, row in nx.all_pairs_shortest_path_length(L) for f,d in row.items()}
assert all(dist[e,f] >= 3 for e,f in combinations(stub.values(), 2))

def fibers(roots):
    forbidden = dict(zip(roots, ({2,3}, {4,5}, {4,5}, {2,3})))
    domains = {e: set(range(6)).difference(*(forbidden[v] for v in e if v in forbidden))
               for e in I}
    W, counts, examples = {}, Counter(), {}

    def visit():
        if len(W) == len(I):
            # No two stubs see each other. Their extension domains factor
            # exactly, including for induced colors.
            opts = [
                [c for c in range(6)
                 if all(c != k or dist[stub[r],e] > (1 if c < 2 else 2)
                        for e,k in W.items())]
                for r in roots
            ]
            for t in product(*opts):
                counts[t] += 1
                if t not in examples:
                    A = W | {stub[r]:c for r,c in zip(roots,t)}
                    for c in range(6):
                        M = [e for e in E if A[e]==c]
                        V = {v for e in M for v in e}
                        assert len(V)==2*len(M)
                        assert c<2 or H.subgraph(V).number_of_edges()==len(M)
                    examples[t] = ''.join(str(A[e]) for e in E)
            return
        av = {e:{c for c in D if all(c!=k or dist[e,f] > (1 if c<2 else 2)
                                     for f,k in W.items())}
              for e,D in domains.items() if e not in W}
        e = min(av, key=lambda e:(len(av[e]),e))
        for c in sorted(av[e]):
            W[e]=c
            visit()
            del W[e]

    visit()
    return counts, examples

for roots in ((4,5,2,6), (4,2,5,6), (4,6,5,2)):
    F,W = fibers(roots)
    ordinary = {''.join(map(str,t)):F[t] for t in product(range(2),repeat=4) if F[t]}
    assert sum(F.values()) > 0
    print("roots", roots, "nonempty unrestricted partner stub tuples", len(F),
          "partner colorings satisfying cross-root disjointness",sum(F.values()),
          "frozen 0011 count", F[0,0,1,1],
          "ordinary slice (tuple: exact number of extensions)",ordinary,
          "0000 lex witness",W.get((0,0,0,0)),flush=True)

# Count local host states before forgetting the ordinary surviving colors.
# For the exceptional states every root has both ordinary stub colors free,
# so the full ordinary slice above is available on EVERY concrete host.
s = []
for c in range(6):
    d = list(combinations(set(range(6))-{c},2))
    s.extend((c,a,b) for a,b in product(d,repeat=2) if not (set(a)&set(b)&{2,3,4,5}))
def exceptional(x,y):
    c,a,b=x
    k,f,g=y
    return (c<2 and k<2 and c!=k and set(a)|set(b)=={2,3,4,5}
            and set(a)==set(g) and set(b)==set(f))
exceptional_states = [(x,y) for x,y in product(s,repeat=2) if exceptional(x,y)]
assert all(all(min(d)>=2 for _,a,b in (x,y) for d in (a,b))
           for x,y in exceptional_states)
print("ordered host-edge states with full surviving colors",len(s),
      "ordered two-edge states",len(s)**2,
      "exceptional labeled host states for each failing root order",len(exceptional_states))
for n,basecount in ((44,31),(48,1)):
    m=3*n//2
    cuts=m*(m-1)//2-3*n
    print("uniform coverage (not separate joined-graph runs): order",n,
          "bases",basecount,"independent cuts per base",cuts,
          "labeled Petersen products",basecount*cuts*15*24,
          "labeled products per Blanusa",basecount*cuts*27*24)
```
