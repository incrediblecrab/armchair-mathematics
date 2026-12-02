```python
from collections import Counter
from itertools import combinations, product
import networkx as nx
from pysat.solvers import Glucose3

# a_i = i, b_i = 5+i. A shift s on u->v joins (u,j) to (v,j+s).
tree = [(i, i+1) for i in range(4)] + [(i, 5+i) for i in range(5)]
chords = [(4, 0)] + [(5+i, 5+(i+2)%5) for i in range(5)]
radii = (1, 1, 2, 3)

def cover(p, w):
    G = nx.Graph()
    G.add_nodes_from(range(10*p))
    for (u, v), s in zip(tree + chords, (0,)*9 + w, strict=True):
        for j in range(p):
            G.add_edge(p*u+j, p*v+(j+s)%p)
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def pentagons(G):
    def extend(path):
        u = path[-1]
        if len(path) == 5:
            if G.has_edge(u, path[0]) and path[1] < u:
                yield path
            return
        for v in G[u]:
            if v > path[0] and v not in path:
                yield from extend(path + (v,))
    for u in G:
        yield from extend((u,))

def formula(G):
    def x(v, c):
        return 4*v+c+1
    F = []
    for u in G:
        F.append([x(u,c) for c in range(4)])
        F.extend([-x(u,c), -x(u,k)] for c,k in combinations(range(4), 2))
        for v,d in nx.single_source_shortest_path_length(G, u, cutoff=3).items():
            if v > u:
                F.extend([-x(u,c), -x(v,c)] for c,r in enumerate(radii) if d <= r)
    return F

def verify_colouring(G, colours):
    # Independent of the CNF: expand each vertex's ball directly in the cover.
    assert len(colours) == len(G)
    for u,c in enumerate(colours):
        ball = {u}
        for _ in range(radii[c]):
            ball = ball | {v for z in ball for v in G[z]}
        assert all(colours[v] != c for v in ball - {u})

def check_drup(F, proof):
    # Each added clause must follow by unit propagation under its negation.
    # Retaining deleted clauses is sound because all retained clauses are implied.
    clauses = list(map(tuple, F))
    checked = 0
    for line in proof:
        words = line.split()
        if not words or words[0] == "d":
            continue
        assert words[-1] == "0"
        C = tuple(map(int, words[:-1]))
        true = {-lit for lit in C}
        conflict = any(-lit in true for lit in true)
        while not conflict:
            before = len(true)
            for D in clauses:
                if any(lit in true for lit in D):
                    continue
                free = [lit for lit in D if -lit not in true]
                if not free:
                    conflict = True
                    break
                if len(free) == 1:
                    true.add(free[0])
            assert conflict or len(true) > before, ("non-RUP clause", C)
        checked += 1
        if not C:
            return checked
        clauses.append(C)
    raise AssertionError("proof did not derive the empty clause")

def solve(G, check_unsat=False, low_only=False):
    F = formula(G)
    if low_only:
        F += [[-(4*u+c+1)] for u in G for c in (2,3)]
    with Glucose3(bootstrap_with=F, with_proof=check_unsat) as s:
        if not s.solve():
            return None, check_drup(F, s.get_proof()) if check_unsat else None
        positive = {lit for lit in s.get_model() if lit > 0}
    chosen = [[c for c in range(4) if 4*u+c+1 in positive] for u in range(len(G))]
    assert all(len(row) == 1 for row in chosen)
    colours = [row[0] for row in chosen]
    verify_colouring(G, colours)
    return "".join("AB23"[c] for c in colours), None

P = cover(1, (0,)*6)
assert nx.is_isomorphic(P, nx.petersen_graph())
cycles = list(pentagons(P))
assert len(cycles) == 12
base_model, base_proof = solve(P, check_unsat=True)
assert base_model is None
print("Petersen: UNSAT; checked RUP additions including empty clause:", base_proof)

depth = list(range(5)) + list(range(1,6))
double_w = tuple((1+depth[u]-depth[v])%2 for u,v in chords)
double_model, _ = solve(cover(2, double_w), low_only=True)
assert double_model is not None
print("Bipartite double cover:", double_w, "checked two-colouring:", double_model)

coeffs = []
for C in cycles:
    directed = set(zip(C, C[1:] + C[:1]))
    coeffs.append(tuple(int((u,v) in directed)-int((v,u) in directed) for u,v in chords))

for p in (2,3):
    ranked = []
    for w in product(range(p), repeat=6):
        if any(w):
            balanced = sum(sum(a*b for a,b in zip(row,w)) % p == 0 for row in coeffs)
            ranked.append((-balanced, w))
    assert len(ranked) == p**6-1
    counts = Counter()
    first_unsat = None
    for neg_balanced,w in sorted(ranked):
        G = cover(p,w)
        actual = sum(1 for _ in pentagons(G))
        assert actual == -p*neg_balanced
        model, _ = solve(G)
        counts[actual, model is not None] += 1
        if sum(counts.values()) == 1:
            print("Most-pentagon example: p, shifts, lifted pentagons, colouring:", p,w,actual,model)
        if model is None and first_unsat is None:
            _, additions = solve(G, check_unsat=True)
            first_unsat = w
            print("COUNTEREXAMPLE: p, shifts, checked RUP additions:", p,w,additions, flush=True)
    print("p =", p, "(lifted pentagons, verified SAT, UNSAT):",
          [(n,counts[n,True],counts[n,False]) for n in sorted({k[0] for k in counts}, reverse=True)])
```
