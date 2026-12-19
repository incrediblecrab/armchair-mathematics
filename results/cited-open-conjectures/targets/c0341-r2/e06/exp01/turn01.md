```python
from itertools import combinations, permutations, product
from functools import lru_cache
import networkx as nx
from pysat.solvers import Solver

# Enumerate plane skeletons by face insertion; deduplicate only up to graph isomorphism.
def insertions(G, faces, depth):
    level = [(G, faces)]
    for _ in range(depth):
        nxt = []
        for H, fs in level:
            v = len(H)
            for i, f in enumerate(fs):
                J = H.copy()
                J.add_edges_from((v, u) for u in f)
                if any(nx.is_isomorphic(J, K) for K, _ in nxt):
                    continue
                newfaces = [tuple(sorted((v, a, b))) for a, b in combinations(f, 2)]
                nxt.append((J, fs[:i] + fs[i+1:] + newfaces))
        level = nxt
    return [H for H, _ in level]

tet = nx.complete_graph(4)
octa = nx.octahedral_graph()
def triangles(G):
    return [t for t in combinations(sorted(G), 3)
            if all(G.has_edge(i, j) for i, j in combinations(t, 2))]
cores = ([("tet", G) for G in insertions(tet, triangles(tet), 3)] +
         [("oct", G) for G in insertions(octa, triangles(octa), 1)])

colors = tuple((1 << i) | (1 << j) for i, j in combinations(range(5), 2))
@lru_cache(None)
def orbit(row):
    # Five palette columns, with their terminal-membership masks.
    return tuple(sorted(sum(1 << j for j, c in enumerate(row) if c & (1 << i))
                        for i in range(5)))
@lru_cache(None)
def representatives(n):
    reps = {}
    for r in product(colors, repeat=n):
        reps.setdefault(orbit(r), r)
    return tuple(reps.values())

def search(G):
    edges = sorted(tuple(sorted(e)) for e in G.edges())
    clauses, edgevars = [], {}
    nv = 0
    def fresh():
        nonlocal nv
        nv += 1
        return nv
    # a,b,c = lengths 1,2,3; all false = deleted. o = a or c.
    for e in edges:
        a, b, c, o = (fresh() for _ in range(4))
        edgevars[e] = a, b, c, o
        clauses.extend([[-a,-b], [-a,-c], [-b,-c], [-a,o], [-c,o], [-o,a,c]])

    nshort = 0
    for m in (3, 4, 5):
        bad = [ls for ls in product((1,2,3), repeat=m) if sum(ls) in (3,5)]
        for p in permutations(sorted(G), m):
            if p[0] != min(p) or p[1] > p[-1]:
                continue
            es = [tuple(sorted((p[i-1], p[i]))) for i in range(m)]
            if all(e in edgevars for e in es):
                for ls in bad:
                    clauses.append([-edgevars[e][l-1] for e,l in zip(es, ls)])
                    nshort += 1

    # A factor literal means "this coloring of my ordered terminals cannot extend".
    # On a path, intersection size 0,1,2 is forbidden by b,a,o, respectively.
    factors = []
    for e, (a,b,c,o) in edgevars.items():
        tab = {orbit(r): (b,a,o)[(r[0] & r[1]).bit_count()]
               for r in representatives(2)}
        factors.append((e,tab))
    remaining = set(G)
    widths = []
    while remaining:
        def boundary(v):
            return tuple(sorted(set().union(*(s for s,_ in factors if v in s)) - {v}))
        v = min(remaining, key=lambda u:(len(boundary(u)),u))
        S = boundary(v)
        widths.append(len(S))
        take = [(s,tab) for s,tab in factors if v in s]
        factors = [(s,tab) for s,tab in factors if v not in s]
        table = {}
        for r in representatives(len(S)):
            x = fresh()
            table[orbit(r)] = x
            assignment = dict(zip(S,r))
            # Match the SAME actual center color in every incident child factor.
            reasons = set()
            for t in colors:
                assignment[v] = t
                reasons.add(tuple(sorted({tab[orbit(tuple(assignment[u] for u in s))]
                                          for s,tab in take})))
            clauses.extend([[-x,*reason] for reason in reasons])
        factors.append((S,table))
        remaining.remove(v)
    assert len(factors) == 1 and not factors[0][0]
    clauses.append([factors[0][1][orbit(())]])
    with Solver(name="cadical195", bootstrap_with=clauses) as solver:
        sat = solver.solve()
        model = set(solver.get_model()) if sat else set()
    witness = [(e,next((i for i,z in enumerate(edgevars[e][:3],1) if z in model),0))
               for e in edges] if sat else None
    return widths, nshort, nv, len(clauses), witness

print("seven-vertex skeletons:", len(cores), flush=True)
for family, G in cores:
    assert nx.check_planarity(G)[0] and len(G) == 7 and len(G.edges) == 15
    print(family, sorted(dict(G.degree()).values()), search(G), flush=True)
```
