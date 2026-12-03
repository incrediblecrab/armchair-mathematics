```python
import os
import shutil
import subprocess
from collections import Counter, defaultdict
from itertools import combinations, islice
from random import Random

import networkx as nx
from pysat.solvers import Solver

plantri = shutil.which("plantri")
if not plantri and os.path.isfile("./plantri") and os.access("./plantri", os.X_OK):
    plantri = "./plantri"

def expand(G, u, v):
    a, b = sorted(set(G[u]) & set(G[v]))
    assert not G.has_edge(a, b)
    x = len(G)
    G.remove_edge(u, v)
    G.add_edges_from((x, w) for w in (u, v, a, b))

def targeted(n):
    m = n - 3
    G = nx.cycle_graph(m)
    G.add_edges_from((p, i) for p in (m, m + 1) for i in range(m))
    expand(G, m, 0)
    return G, (m + 2, 1)

def sample(n):
    if plantri:
        cmd = [plantri, "-c4", "-g", str(n)]
        with subprocess.Popen(cmd, stdout=subprocess.PIPE, stderr=subprocess.PIPE) as p:
            records = list(islice((s.strip() for s in p.stdout
                                   if s.strip() not in (b"", b">>graph6<<")), 100))
            if len(records) == 100:
                p.terminate()
            p.wait()
            if len(records) < 100 and p.returncode:
                raise RuntimeError((cmd, p.stderr.read().decode()))
        if not records:
            raise RuntimeError(("no plantri records", cmd))
        return "plantri", [nx.from_graph6_bytes(s) for s in records]

    # Offline substitute: grow from the octahedron and reject exact isomorphs.
    rng = Random(140018 + n)
    buckets = defaultdict(list)
    result = []
    for _ in range(10000):
        G = nx.octahedral_graph()
        while len(G) < n:
            expand(G, *rng.choice(sorted(G.edges())))
        key = tuple(sorted((len(G[v]), tuple(sorted(len(G[w]) for w in G[v])))
                           for v in G))
        if any(nx.is_isomorphic(G, H) for H in buckets[key]):
            continue
        buckets[key].append(G)
        result.append(G)
        if len(result) == 100:
            break
    return "octahedral expansions, exact isomorphism rejection", result

colors = range(4)
pairs = list(combinations(colors, 2))

def lit(v, c):
    return 4*v + c + 1

def unrestricted(N):
    cnf = []
    for v, neighbors in enumerate(N):
        cnf.append([lit(v, c) for c in colors])
        cnf.extend([-lit(v, a), -lit(v, b)] for a, b in pairs)
        t = min(len(neighbors), 3)
        if t:
            for S in combinations(colors, t - 1):
                cnf.append([lit(w, c) for w in neighbors for c in colors if c not in S])
    return cnf

def inspect_missing(G, edge, mask):
    H = G.copy()
    H.remove_edge(*edge)
    ok, emb = nx.check_planarity(H)
    assert ok and not H.is_multigraph() and not nx.number_of_selfloops(H)
    visited = set()
    faces = [emb.traverse_face(u, v, visited) for u in emb for v in emb[u]
             if (u, v) not in visited]
    outer, = [f for f in faces if len(f) != 3]
    assert len(outer) == len(set(outer)) == 4
    N = [sorted(H[v]) for v in range(len(H))]
    with Solver(name="m22", bootstrap_with=unrestricted(N)) as independent:
        assert not independent.solve(), "disagreement on unrestricted deletion CNF"
    print("MISSING 11: deleted (deg4,deg5) edge", edge, "pattern mask", mask,
          "outer face", outer, "face lengths", dict(Counter(map(len, faces))))
    print("Deletion rotation, indexed from zero:",
          [list(emb.neighbors_cw_order(v)) for v in range(len(H))])
    print("Local proof tools:", {s: shutil.which(s) for s in
          ("cadical", "drat-trim", "lrat-check", "lrat-trim")}, flush=True)
    raise SystemExit

def test(G, special=None):
    n = len(G)
    assert set(G) == set(range(n)) and not G.is_multigraph() and not nx.number_of_selfloops(G)
    assert G.number_of_edges() == 3*n-6 and nx.check_planarity(G)[0]
    assert nx.node_connectivity(G) >= 4
    N = [tuple(sorted(G[v])) for v in range(n)]
    E = [(u, v) for u in range(n) if len(N[u]) == 4 for v in N[u] if len(N[v]) == 5]
    if special is not None:
        assert special in E
    rem = [(tuple(w for w in N[u] if w != v), tuple(w for w in N[v] if w != u))
           for u, v in E]
    masks = [0]*len(E)
    example = {}
    nextvar = 4*n
    with Solver(name="g4", bootstrap_with=unrestricted(N)) as s:
        def record():
            positive = {a for a in s.get_model() if a > 0}
            choices = [[c for c in colors if lit(v, c) in positive] for v in range(n)]
            assert all(len(q) == 1 for q in choices)
            col = [q[0] for q in choices]
            diversity = lambda W: len({col[w] for w in W})
            assert all(diversity(W) >= min(3, len(W)) for W in N)
            for i, (U, V) in enumerate(rem):
                pattern = 2*int(diversity(U) >= 3) + int(diversity(V) >= 3)
                masks[i] |= 1 << pattern
                if E[i] == special and pattern == 3 and not example:
                    u, v = special
                    sizes = [diversity(U if w == u else V if w == v else N[w])
                             for w in range(n)]
                    assert min(sizes) >= 3
                    example.update(coloring="".join(map(str, col)), seen=sizes)

        assert s.solve()
        record()
        initial = sum(bool(mask & 8) for mask in masks)
        gates = []
        for subsets in rem:
            edge_gates = []
            for W in subsets:
                nextvar += 1
                A = nextvar
                edge_gates.append(A)
                failures = []
                for S in pairs:
                    # A requires a neighbor outside each two-color set.
                    s.add_clause([-A] + [lit(w, c) for w in W for c in colors if c not in S])
                    nextvar += 1
                    B = nextvar
                    failures.append(B)
                    for w in W:
                        s.add_clause([-B] + [lit(w, c) for c in S])
                # Not A requires some two-color set to contain every neighbor color.
                s.add_clause([A] + failures)
            gates.append(edge_gates)

        calls11 = 0
        for pattern in (3, 2, 1, 0):
            for i, (a, b) in enumerate(gates):
                if masks[i] & (1 << pattern):
                    continue
                calls11 += int(pattern == 3)
                if s.solve(assumptions=[a if pattern & 2 else -a, b if pattern & 1 else -b]):
                    record()
                    assert masks[i] & (1 << pattern)
    for i, mask in enumerate(masks):
        if not mask & 8:
            inspect_missing(G, E[i], mask)
    return Counter(masks), initial, calls11, example, (masks[E.index(special)] if special else None)

print("Mask bit index = 2*(degree-4 endpoint survives) + (degree-5 endpoint survives).",
      flush=True)
for n in range(14, 19):
    G, edge = targeted(n)
    _, _, _, witness, mask = test(G, edge)
    print("Explicit family:", "n", n, "edge", edge, "mask", mask, witness, flush=True)
    source, graphs = sample(n)
    hist = Counter()
    initial = calls = nonempty = 0
    for G in graphs:
        h, k, j, _, _ = test(G)
        hist.update(h)
        initial += k
        calls += j
        nonempty += bool(h)
    print("Sample:", "n", n, "source", source, "graphs", len(graphs),
          "with eligible edges", nonempty, "eligible edges", sum(hist.values()),
          "exact mask histogram", dict(sorted(hist.items())),
          "11 cleared by first witnesses", initial, "additional 11 SAT calls", calls,
          flush=True)
```
