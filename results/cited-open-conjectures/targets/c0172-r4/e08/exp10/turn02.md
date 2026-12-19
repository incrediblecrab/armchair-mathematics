```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Minisat22

# Test an induction step before enumerating individual deeper chains:
# can every proper pentagon tuple be exported with all five vertices
# ALREADY seeing three colors? If so, its neighbor sets can only improve
# at the following seam, for every dihedral alignment.
def barrel(k):
    G = nx.Graph()
    for i in range(k):
        a, b = 1+i, 1+k+i
        an, bn = 1+(i+1)%k, 1+k+(i+1)%k
        G.add_edges_from([(0,a), (a,an), (b,bn), (2*k+1,b),
                          (a,b), (an,b)])
    return G

def canonical(t):
    return min(tuple(t[(j+s*i)%len(t)] for i in range(len(t)))
               for j in range(len(t)) for s in (-1,1))

def norm(t):
    seen = {}
    return tuple(seen.setdefault(x,len(seen)) for x in t)

proper = sorted({norm(t) for t in product(range(4), repeat=5)
                 if all(t[i] != t[(i+1)%5] for i in range(5))})
assert len(proper) == 10
print("Proper tuple representatives:", [''.join(map(str,t)) for t in proper],
      flush=True)

def strong(G, faces, incoming, outgoing, marks):
    # Every actual marked-face center must see a rainbow triple. Conversely,
    # its missing fourth color satisfies each touched corner locally. Thus
    # elimination of the center here is exact, even for the saturated output test.
    touched = {v for f in marks for v in f}
    required = set(G).difference(incoming)
    def x(v,c):
        return 4*v+c+1
    cnf = []
    for v in G:
        cnf.append([x(v,c) for c in range(4)])
        cnf.extend([-x(v,c),-x(v,d)] for c,d in combinations(range(4),2))
    diff = {tuple(sorted(e)) for f in marks for e in combinations(f,2)}
    diff.update(tuple(sorted((v,incoming[(i+1)%5])))
                for i,v in enumerate(incoming))
    for u,v in diff:
        cnf.extend([-x(u,c),-x(v,c)] for c in range(4))
    for v in required-touched:
        assert len(G[v]) >= 3
        cnf.extend([x(w,c) for w in G[v] for c in pair]
                   for pair in combinations(range(4),2))
    passed = []
    with Minisat22(bootstrap_with=cnf) as sat:
        for j,t in enumerate(proper):
            if sat.solve(assumptions=[x(v,c) for v,c in zip(outgoing,t)]):
                model = set(sat.get_model())
                phi = {v:next(c for c in range(4) if x(v,c) in model) for v in G}
                seen = {v:{phi[w] for w in G[v]} for v in required}
                for f in marks:
                    missing = set(range(4)) - {phi[v] for v in f}
                    assert len(missing) == 1
                    c, = missing
                    for v in f:
                        if v in seen:
                            seen[v].add(c)
                assert all(len(s) >= 3 for s in seen.values())
                assert all(phi[v] != phi[incoming[(i+1)%5]]
                           for i,v in enumerate(incoming))
                passed.append(j)
    return tuple(passed)

def check(name, P):
    planar,E = nx.check_planarity(P)
    conn = nx.node_connectivity(P)
    if not planar or conn != 5 or P.number_of_edges() != 3*len(P)-6:
        print(name, "excluded: planar, connectivity, edges =",
              planar, conn, P.number_of_edges(), flush=True)
        return
    visited = set()
    F = []
    for u in E:
        for v in E[u]:
            if (u,v) not in visited:
                f = E.traverse_face(u,v,visited)
                assert len(f) == 3
                F.append(tuple(sorted(f)))
    F.sort()
    R = {v:canonical(list(E.neighbors_cw_order(v))) for v in P if P.degree(v)==5}
    autos = list(nx.isomorphism.GraphMatcher(P,P).isomorphisms_iter())
    seeds = [(-1,o) for o in R if o == min(a[o] for a in autos)]
    layers = [(i,o) for i in R for o in R
              if nx.shortest_path_length(P,i,o) >= 3 and
              (i,o) == min((a[i],a[o]) for a in autos)]
    for tag, pieces in [('seed',seeds),('layer',layers)]:
        hist, failures = Counter(), Counter()
        first = None
        for i,o in pieces:
            I, O = R.get(i,()), R[o]
            assert not set(I).intersection(O)
            G = P.subgraph(set(P)-{i,o})
            faces = [f for f in F if i not in f and o not in f]
            opts = {():-1}
            for m in range(32):
                protected = {O[j] for j in range(5) if m>>j & 1}
                opts.setdefault(tuple(f for f in faces if protected.isdisjoint(f)),m)
            for marks,m in opts.items():
                ok = strong(G,faces,I,O,marks)
                hist[len(ok)] += 1
                if len(ok) < 10:
                    absent = tuple(j for j in range(10) if j not in ok)
                    failures[absent] += 1
                    if first is None:
                        first = (i,o,I,O,m,absent)
        print(name, tag, "piece orbits",len(pieces),
              "number of saturated proper output orbits -> marked tests",sorted(hist.items()),
              "first failure (holes, rims, mask, absent indices)",first,
              "top missing-index sets", failures.most_common(3), flush=True)

for k in (5,6,7,8,9):
    check('barrel'+str(k), barrel(k))
for code in (b'QhfBKWFAWD`B?bA@b?GCFK_Nw??', b'Q|eKKE@_M?gBTD[?b_OKC?kcB_G'):
    check(code.decode(),nx.from_graph6_bytes(code))
```
