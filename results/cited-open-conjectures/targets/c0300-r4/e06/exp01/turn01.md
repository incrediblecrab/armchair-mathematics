```python
import gzip
import itertools as it
import json
import shutil
import tempfile
import time
from collections import Counter, defaultdict
from pathlib import Path

import networkx as nx
from pysat.solvers import Solver

start = time.monotonic()
out = Path(tempfile.mkdtemp(prefix="ht25-", dir="."))
print("artifacts", str(out), "generators",
      {p: shutil.which(p) for p in ("plantri", "fullgen", "geng", "nauty-geng")},
      flush=True)

# First census stratum: 16 cubic kernel vertices, four twice-subdivided
# edges and one once-subdivided edge. The marked dual edges must be a
# perfect matching: a double subdivision precludes any other marked edge
# on either incident face, by the cofacial edge-maximality reduction.
def triangulations(n):
    T = nx.complete_graph(4)
    for v in range(4, n):
        T.add_edges_from((v, u) for u in (0, 1, v - 1))
    seen = defaultdict(list)
    todo = []

    def insert(D):
        key = nx.weisfeiler_lehman_graph_hash(D)
        if not any(nx.is_isomorphic(D, E) for E in seen[key]):
            seen[key].append(D)
            todo.append(D)

    insert(T)
    while todo:
        D = todo.pop()
        ok, emb = nx.check_planarity(D)
        assert ok
        side = {}
        faces = []
        for a in D:
            for b in D[a]:
                if (a, b) not in side:
                    face = emb.traverse_face(a, b)
                    assert len(face) == 3
                    for i in range(3):
                        side[face[i - 1], face[i]] = len(faces)
                    faces.append(face)
        yield D, side
        # The edge-flip graph of sphere triangulations of fixed order is connected.
        for a, b in D.edges():
            c, = set(faces[side[a, b]]) - {a, b}
            d, = set(faces[side[b, a]]) - {a, b}
            if not D.has_edge(c, d):
                E = D.copy()
                E.remove_edge(a, b)
                E.add_edge(c, d)
                insert(E)

def perfect_matchings(D, remaining):
    if not remaining:
        yield ()
        return
    a = min(remaining)
    for b in sorted(remaining.intersection(D[a])):
        for rest in perfect_matchings(D, remaining - {a, b}):
            yield ((a, b),) + rest

kernels = candidates = 0
with gzip.open(out / "candidates.g6.gz", "wt") as stream:
    for D, side in triangulations(10):
        kernels += 1
        edges = sorted(tuple(sorted(e)) for e in D.edges())
        index = {e: i for i, e in enumerate(edges)}
        maps = [[index[tuple(sorted((p[a], p[b])))] for a, b in edges]
                for p in nx.isomorphism.GraphMatcher(D, D).isomorphisms_iter()]
        seen = set()
        for matching in perfect_matchings(D, set(D)):
            ids = tuple(index[e] for e in matching)
            for s in ids:
                doubles = tuple(sorted(set(ids) - {s}))
                key = (s, doubles)
                if key in seen:
                    continue
                seen.update((p[s], tuple(sorted(p[i] for i in doubles))) for p in maps)
                G = nx.Graph()
                G.add_nodes_from(range(25))
                k = 16
                for i, (a, b) in enumerate(edges):
                    u, v = side[a, b], side[b, a]
                    if i == s:
                        nx.add_path(G, (u, 24, v))
                    elif i in doubles:
                        nx.add_path(G, (u, k, k + 1, v))
                        k += 2
                    else:
                        G.add_edge(u, v)
                assert k == 24 and not any(nx.triangles(G).values())
                assert Counter(dict(G.degree()).values()) == {3: 16, 2: 9}
                stream.write(nx.to_graph6_bytes(G, header=False).decode("ascii"))
                candidates += 1
assert kernels == 233
print("complete stratum: kernels", kernels, "nonisomorphic candidates", candidates,
      "generation seconds", round(time.monotonic() - start, 2), flush=True)

# Try to attain an independently proved upper bound. An internal edge ab
# of a path u-a-b-v has disjoint endpoint events, each of measure 3/8.
# Including u,v misses both events, so the joint is at most 2/8.
# Without this upper bound use the single-vertex marginal bound 3/8.
def joint_certificate(G):
    u, v = sorted(G[24])
    H = G.copy()
    H.remove_node(24)
    path = next(((a, b) for a in H[u] for b in H[v] if H.has_edge(a, b)), None)
    h = 2 if path else 3
    var = lambda i, c: 8 * i + c + 1
    cu = {0, 1, 2}
    cv = {0, 1, 3} if h == 2 else cu
    with Solver(name="g4") as sat:
        for i in H:
            if i in (u, v):
                cols = cu if i == u else cv
                for c in range(8):
                    sat.add_clause([var(i, c) if c in cols else -var(i, c)])
            else:
                for six in it.combinations(range(8), 6):
                    sat.add_clause([var(i, c) for c in six])
        for a, b in H.edges():
            for c in range(8):
                sat.add_clause([-var(a, c), -var(b, c)])
        sat.conf_budget(3000)
        if sat.solve_limited() is not True:
            return None
        model = set(sat.get_model())
    masks = [0] * 8
    for i in H:
        colors = [c for c in range(8) if var(i, c) in model]
        assert len(colors) >= 3
        for c in colors[:3]:
            masks[c] |= 1 << i
    assert all(sum((m >> i) & 1 for m in masks) == 3 for i in H)
    assert all(not ((m >> a) & (m >> b) & 1) for m in masks for a, b in H.edges())
    assert sum((m >> u) & (m >> v) & 1 for m in masks) == h
    return h, path, [format(m, "x") for m in masks]

hist = Counter()
examples = {}
pending = 0
with gzip.open(out / "candidates.g6.gz", "rt") as graphs, \
     gzip.open(out / "optimal.jsonl.gz", "wt") as certs, \
     gzip.open(out / "pending.g6.gz", "wt") as todo:
    for line in graphs:
        g6 = line.strip()
        result = (joint_certificate(nx.from_graph6_bytes(g6.encode("ascii")))
                  if time.monotonic() - start < 265 else None)
        if result is None:
            todo.write(line)
            pending += 1
        else:
            h, path, masks = result
            record = [g6, h, path, masks]
            certs.write(json.dumps(record) + "\n")
            hist[h] += 1
            examples.setdefault(h, record)
assert sum(hist.values()) + pending == candidates
print("certified optimal joint numerators over 8", dict(hist),
      "pending (NOT failures)", pending, "examples", json.dumps(examples),
      "seconds", round(time.monotonic() - start, 2))
```
