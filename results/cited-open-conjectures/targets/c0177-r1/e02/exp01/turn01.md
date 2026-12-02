```python
from collections import Counter, deque
from itertools import combinations, product
from time import monotonic
import networkx as nx
from pysat.solvers import Solver

S = (1, 1, 2, 3)
P = [p for p in product(*(range(s + 1) for s in S)) if p.count(0) == 1]
idx = {p: i for i, p in enumerate(P)}
N = len(P)
J = [sum(1 << j for j, q in enumerate(P)
         if all(a + 1 + b > s for a, b, s in zip(p, q, S))) for p in P]

def cubic_bases(n):
    # Label vertices in discovery order. When expanding i, its undiscovered
    # neighbours can always be given the next consecutive labels.
    G = nx.empty_graph(n)
    reps = []
    def visit(i, discovered):
        if i == n:
            assert discovered == n and all(d == 3 for _, d in G.degree())
            if not any(nx.is_isomorphic(G, H) for H in reps):
                reps.append(G.copy())
            return
        if i == discovered:
            return
        need = 3 - G.degree(i)
        old = [v for v in range(i + 1, discovered)
               if G.degree(v) < 3 and not G.has_edge(i, v)]
        for k in range(max(0, need - (n - discovered)), min(need, len(old)) + 1):
            fresh = tuple(range(discovered, discovered + need - k))
            for chosen in combinations(old, k):
                edges = [(i, v) for v in chosen + fresh]
                G.add_edges_from(edges)
                visit(i + 1, discovered + len(fresh))
                G.remove_edges_from(edges)
    visit(0, 1)
    return reps

def edge_reps(G):
    remaining = {tuple(sorted(e)) for e in G.edges()} - {
        tuple(sorted(e)) for e in nx.bridges(G)}
    autos = list(nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
    while remaining:
        u, v = min(remaining)
        yield u, v
        remaining -= {tuple(sorted((f[u], f[v]))) for f in autos}

def geometry(G):
    return [dict(nx.single_source_shortest_path_length(G, v)) for v in range(len(G))]

def relation(G, u, v):
    d = geometry(G)
    n = len(G)
    conflicts = [[sum(1 << w for w in range(n) if 0 < d[x][w] <= s)
                  for s in S] for x in range(n)]
    order = list(nx.bfs_tree(G, u))
    classes = [0] * 4
    balls = {x: [[sum(1 << w for w in range(n) if d[x][w] <= t)
                  for t in range(s)] for s in S] for x in (u, v)}
    def profile(x):
        return idx[tuple(next((t for t, b in enumerate(scales) if b & mask), s)
                         for scales, mask, s in zip(balls[x], classes, S))]
    pairs = set()
    leaves = 0
    def dfs(k):
        nonlocal leaves
        if k == n:
            leaves += 1
            pairs.add((profile(u), profile(v)))
            return
        x = order[k]
        bit = 1 << x
        for c in range(4):
            if not classes[c] & conflicts[x][c]:
                classes[c] |= bit
                dfs(k + 1)
                classes[c] ^= bit
    dfs(0)
    return pairs, leaves

def transition(pairs):
    rows = [0] * N
    for i, j in pairs:
        rows[i] |= J[j]
    return tuple(rows)

def multiplier(B):
    cache = {0: 0}
    def image(r):
        if r not in cache:
            bit = r & -r
            cache[r] = B[bit.bit_length() - 1] | image(r ^ bit)
        return cache[r]
    return lambda A: tuple(map(image, A))

def diagonal(A):
    return sum(1 << i for i, row in enumerate(A) if row & (1 << i))

def full_sat(G):
    d = geometry(G)
    var = lambda v, c: 4 * v + c + 1
    cnf = []
    for v in range(len(G)):
        cnf.append([var(v, c) for c in range(4)])
        cnf.extend([ -var(v, a), -var(v, b)] for a, b in combinations(range(4), 2))
    for u, v in combinations(range(len(G)), 2):
        cnf.extend([-var(u, c), -var(v, c)] for c, s in enumerate(S) if d[u][v] <= s)
    with Solver(name="g4", bootstrap_with=cnf, with_proof=True) as solver:
        if not solver.solve():
            proof = solver.get_proof()
            return "UNSAT", len(cnf), proof
        pos = set(x for x in solver.get_model() if x > 0)
    colors = [next(c for c in range(4) if var(v, c) in pos) for v in range(len(G))]
    assert all(colors[u] != colors[v] or d[u][v] > S[colors[u]]
               for u, v in combinations(range(len(G)), 2))
    return "SAT", len(cnf), "".join("AB23"[c] for c in colors)

def ring(word, examples):
    G = nx.Graph()
    offset = 0
    ports = []
    for letter in word:
        F, u, v = examples[letter]
        G.add_nodes_from(range(offset, offset + len(F)))
        G.add_edges_from((offset + x, offset + y) for x, y in F.edges())
        ports.append((offset + u, offset + v))
        offset += len(F)
    G.add_edges_from((ports[i - 1][1], ports[i][0]) for i in range(len(ports)))
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def main():
    pet = nx.petersen_graph()
    bases = [("P", pet)]
    for n in (4, 6, 8):
        graphs = cubic_bases(n)
        assert len(graphs) == {4: 1, 6: 2, 8: 5}[n]
        bases += [(f"{n}.{i}", G) for i, G in enumerate(graphs)]
    matrices, names, examples, ids = [], [], [], {}
    nfrag = 0
    for name, G in bases:
        details = []
        for u, v in edge_reps(G):
            nfrag += 1
            F = G.copy()
            F.remove_edge(u, v)
            pairs, leaves = relation(F, u, v)
            letters = []
            for x, y, R in ((u, v, pairs), (v, u, {(j, i) for i, j in pairs})):
                A = transition(R)
                if A not in ids:
                    ids[A] = len(matrices)
                    matrices.append(A)
                    names.append((name, x, y))
                    examples.append((F, x, y))
                letters.append(ids[A])
            details.append(((u, v), leaves, len(pairs), letters))
        print("base", name, "g6", nx.to_graph6_bytes(G, header=False).decode().strip(),
              "(edge,colourings,profile pairs,letters)", details, flush=True)

    print("profiles", N, "unordered fragments", nfrag, "distinct matrices", len(matrices))
    print("Petersen intact", full_sat(pet)[:2])
    for k in (2, 3):
        print("Petersen-fragment ring", k, full_sat(ring((0,) * k, examples)))
    common = tuple(__import__("functools").reduce(int.__and__, col) for col in zip(*matrices))
    cp = multiplier(common)
    print("common transitions", sum(r.bit_count() for r in common),
          "common square/cube diagonal intersection",
          [P[i] for i in range(N) if diagonal(cp(common)) & diagonal(cp(cp(common))) & (1 << i)])

    mul = [multiplier(B) for B in matrices]
    seen = {}
    queue = deque()
    depths = Counter()
    best = N + 1
    def register(A, w):
        nonlocal best
        if A in seen:
            return False
        seen[A] = w
        queue.append(A)
        depths[len(w)] += 1
        tr = diagonal(A).bit_count()
        best = min(best, tr)
        if tr == 0:
            G = ring(w, examples)
            print("ZERO DIAGONAL", w, [names[i] for i in w], "edges", sorted(G.edges()))
            status, nc, cert = full_sat(G)
            print("FULL DISTANCE CNF", status, nc, "certificate", cert, flush=True)
            assert status == "UNSAT"
            return True
        return False
    for i, A in enumerate(matrices):
        for j, fn in enumerate(mul):
            if register(fn(A), (i, j)):
                return
    print("distinct two-letter products", len(seen), flush=True)
    start = monotonic()
    while queue:
        A = queue.popleft()
        for j, fn in enumerate(mul):
            if register(fn(A), seen[A] + (j,)):
                return
        if len(seen) > 160000 or monotonic() - start > 145:
            print("NOT SATURATED", len(seen), "pending", len(queue), "depths", sorted(depths.items()))
            return
    print("SATURATED", len(seen), "shortest-witness lengths", sorted(depths.items()),
          "minimum number of diagonal entries", best)

main()
```
