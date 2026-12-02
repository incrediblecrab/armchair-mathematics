```python
from pathlib import Path
from collections import Counter, defaultdict
from itertools import combinations
from importlib.util import find_spec
from shutil import which
import networkx as nx

cwd = Path.cwd()
if cwd not in (Path(cwd.anchor), Path.home()):
    assets = sorted(str(p.relative_to(cwd)) for p in cwd.rglob("*")
                    if p.is_file() and not p.is_symlink() and
                    (p.suffix.lower() in {".g6", ".s6", ".gpg", ".gpg6", ".graph6"}
                     or any(s in p.name.lower() for s in ("oddness", "snark", "census", "graph6"))))
    print("Local census/data candidates:", assets[:100], "total:", len(assets))
print("Canonical-label tools:", {x: which(x) for x in
      ("labelg", "nauty-labelg", "shortg", "nauty-shortg", "bliss")})
print("Optional packages:", {x: find_spec(x) is not None for x in
      ("pynauty", "igraph", "sage", "pysat")})

seeds = [
("kgAQpW??K?`????H?Ao?U?G??A???G??C??H??A???G???Q???E???J????????@???OC???A?????????@G????U????Ao???@??????O?????@G?????_????@G?????O?????@??????AO_?????o?????@W",
 "423013110321002150413102101040310242131003150412103101002410321010"),
("kgAQpW??G?_????H?Ao?U?G??A???K??C??H??A???G???QA??E???J????????@G???C?G???????????@G????U????Ao???@??????O?????@C?????_????@G?????O?????@??????AO?G????o?????@W",
 "012154232101300141540213031010024103210103150412103101002410321010"),
("k`c?@GUAo??@O@??????Q?@W?Ao?????C?G@??G???????Q???U???J???O????O????C_???G???@G???@?????O????AOC???B?????UO???????????o?????GG???????O?????????AO?????Ao?????@W",
 "451101520423100130432012102310031504121031010024103210105104321010"),
]

def edge(u, v):
    return min(u, v), max(u, v)

def cyclic_four_cuts(g):
    # A set of edges is in the cut space iff it has even intersection
    # with each fundamental cycle. Find all weight-four sets by pair XOR.
    edges = sorted(edge(u, v) for u, v in g.edges())
    idx = {e: i for i, e in enumerate(edges)}
    tree = nx.bfs_tree(g, 0).to_undirected()
    sig = [0] * len(edges)
    chords = [e for e in edges if not tree.has_edge(*e)]
    for bit, (u, v) in enumerate(chords):
        path = nx.shortest_path(tree, u, v)
        for e in [(u, v)] + [edge(x, y) for x, y in zip(path, path[1:])]:
            sig[idx[e]] |= 1 << bit
    buckets = defaultdict(list)
    for i, j in combinations(range(len(edges)), 2):
        buckets[sig[i] ^ sig[j]].append((i, j))
    for pairs in buckets.values():
        for (i, j), (k, l) in combinations(pairs, 2):
            if j >= k:  # accept precisely the pairing (smallest two, largest two)
                continue
            cut = [edges[t] for t in (i, j, k, l)]
            h = g.copy()
            h.remove_edges_from(cut)
            parts = list(nx.connected_components(h))
            if len(parts) != 2 or not all(h.subgraph(p).number_of_edges() >= len(p) for p in parts):
                continue
            assert all((u in parts[0]) != (v in parts[0]) for u, v in cut)
            yield parts

def relabel(g, vertices):
    vs = sorted(vertices)
    ix = {v: i for i, v in enumerate(vs)}
    h = nx.Graph()
    h.add_nodes_from(range(len(vs)))
    h.add_edges_from((ix[u], ix[v]) for u, v in g.subgraph(vs).edges())
    return h

fragments = []
for seed_id, (text, digits) in enumerate(seeds):
    g = nx.from_graph6_bytes(text.encode())
    assert len(g) == 44 and set(dict(g.degree()).values()) == {3}
    es = sorted(edge(u, v) for u, v in g.edges())
    assert len(es) == len(digits) == 66 and set(digits) <= set("012345")
    line = nx.relabel_nodes(nx.line_graph(g), lambda e: edge(*e))
    for i, e in enumerate(es):
        near = nx.single_source_shortest_path_length(line, e, cutoff=1 if digits[i] in "01" else 2)
        assert not any(digits[i] == digits[j] and f in near for j, f in enumerate(es[:i]))
    cut_types = Counter()
    for parts in cyclic_four_cuts(g):
        ids = []
        for vs in parts:
            h = relabel(g, vs)
            assert sum(3 - d for _, d in h.degree()) == 4
            fid = next((i for i, rep in enumerate(fragments)
                        if len(h) == len(rep) and nx.is_isomorphic(h, rep)), None)
            if fid is None:
                fid = len(fragments)
                fragments.append(h)
            ids.append(fid)
        cut_types[tuple(sorted(ids))] += 1
    print("Seed", seed_id, "SAT certificate verified; cyclic cuts:", sum(cut_types.values()),
          "by fragment IDs:", sorted(cut_types.items()))

print("Fragment types:", len(fragments))
for i, h in enumerate(fragments):
    print(i, len(h), nx.to_graph6_bytes(h, header=False).strip().decode())
print("Eligible unordered fragment pairs, including self-pairs:",
      sum(1 for i, a in enumerate(fragments) for b in fragments[i:] if len(a) + len(b) <= 44))
```
