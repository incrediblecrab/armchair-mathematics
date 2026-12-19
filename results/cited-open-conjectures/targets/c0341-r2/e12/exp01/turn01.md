```python
import itertools as it
import shutil
import importlib.util
import networkx as nx
from collections import Counter, defaultdict

# Traverse the connected flip graph of simple spherical triangulations on 9 vertices.
g = nx.complete_graph(4)
face = (0, 1, 2)
for v in range(4, 9):
    g.add_edges_from((v, u) for u in face)
    face = (face[0], face[1], v)

def fingerprint(h):
    return tuple(sorted((h.degree(v), tuple(sorted(h.degree(w) for w in h[v]))) for v in h))

queue = [g]
seen = defaultdict(list)
seen[fingerprint(g)].append(g)
for h in queue:
    planar, emb = nx.check_planarity(h)
    assert planar
    for a, b in list(h.edges()):
        c = emb.traverse_face(a, b)[2]
        d = emb.traverse_face(b, a)[2]
        if h.has_edge(c, d):
            continue
        j = h.copy()
        j.remove_edge(a, b)
        j.add_edge(c, d)
        bucket = seen[fingerprint(j)]
        if not any(nx.is_isomorphic(j, old) for old in bucket):
            bucket.append(j)
            queue.append(j)

roots = [h for h in queue if nx.node_connectivity(h) >= 4]
print("triangulations", len(queue), "4-connected", len(roots))
print("tools", {s: shutil.which(s) for s in ("g++", "clang++", "z3")},
      "z3py", importlib.util.find_spec("z3") is not None)
for h in roots:
    degrees = sorted(dict(h.degree()).values())
    if degrees == [4]*7 + [7]*2:
        print("excluded B7")
        continue
    E = sorted(tuple(sorted(e)) for e in h.edges())
    cuts = []
    for S in it.combinations(range(9), 4):
        comps = list(nx.connected_components(h.subgraph(set(h)-set(S))))
        for n in range(1, len(comps)):
            for idx in it.combinations(range(len(comps)), n):
                A = set.union(*(comps[i] for i in idx))
                B = set(h)-set(S)-A
                if min(A) > min(B):
                    continue
                mA, mB = (sum(bool(set(e) & T) for e in E) for T in (A, B))
                cuts.append((max(mA, mB), abs(mA-mB), S, sorted(A), sorted(B), mA, mB))
    print("root", "".join(map(str, degrees)), "edges", " ".join(f"{a}{b}" for a,b in E))
    print("best four-vertex split", min(cuts) if cuts else None,
          "split sizes", sorted(Counter(tuple(sorted((c[-2], c[-1]))) for c in cuts).items()))
```
