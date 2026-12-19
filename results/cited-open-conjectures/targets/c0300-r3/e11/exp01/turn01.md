```python
import itertools as it
import importlib.util
import pickle
import shutil
import subprocess
import tempfile
import time
from pathlib import Path
import networkx as nx

work = Path(tempfile.mkdtemp(prefix="tetra38-", dir=".")).resolve()
print("WORK", work, flush=True)
print("optional tools",
      {x: shutil.which(x) for x in ("geng", "nauty-geng", "cddexec", "glpsol")},
      {x: importlib.util.find_spec(x) is not None for x in ("cdd", "ppl", "igraph", "pynauty", "highspy")},
      flush=True)

def adjacency(G):
    return tuple(sum(1 << v for v in G[u]) for u in range(len(G)))

def canon(a):
    n = len(a)
    def search(part):
        while True:
            masks = [sum(1 << v for v in c) for c in part]
            out = []
            for c in part:
                groups = {}
                for v in c:
                    s = tuple((a[v] & m).bit_count() for m in masks)
                    groups.setdefault(s, []).append(v)
                out.extend(groups[s] for s in sorted(groups))
            if len(out) == len(part):
                break
            part = out
        cells = [(len(c), i) for i, c in enumerate(part) if len(c) > 1]
        if not cells:
            order = [c[0] for c in part]
            return tuple(sum(((a[v] >> w) & 1) << j for j, w in enumerate(order)) for v in order)
        _, i = min(cells)
        c = part[i]
        # True or false twins can be exchanged while fixing every other vertex.
        seen = set()
        keys = []
        for v in c:
            if any((a[v] ^ a[w]) & ~((1 << v) | (1 << w)) == 0 for w in seen):
                continue
            seen.add(v)
            keys.append(search(part[:i] + [[v], [w for w in c if w != v]] + part[i+1:]))
        return min(keys)
    return search([[v for v in range(n) if a[v].bit_count() == d]
                   for d in range(4) if any(b.bit_count() == d for b in a)])

def graph(a):
    G = nx.Graph()
    G.add_nodes_from(range(len(a)))
    G.add_edges_from((i, j) for i, b in enumerate(a) for j in range(i) if b >> j & 1)
    return G

geng = shutil.which("geng") or shutil.which("nauty-geng")
def connected_hosts(n):
    if n == 1:
        yield nx.empty_graph(1)
    elif geng:
        data = subprocess.run([geng, "-qctD3", str(n)], capture_output=True, check=True).stdout
        for line in data.splitlines():
            yield nx.from_graph6_bytes(line)
    else:
        level = {canon(adjacency(T)) for T in nx.nonisomorphic_trees(n)
                 if max(dict(T.degree()).values()) <= 3}
        while level:
            nxt = set()
            for a in sorted(level):
                yield graph(a)
                spare = [i for i in range(n) if a[i].bit_count() < 3]
                for i, j in it.combinations(spare, 2):
                    if (a[i] >> j) & 1 or a[i] & a[j]:
                        continue
                    b = list(a)
                    b[i] |= 1 << j
                    b[j] |= 1 << i
                    nxt.add(canon(b))
            level = nxt

# A nonport leaf can always be restored at exact marginal 3/8:
# its neighbor is absent with probability 5/8. Hence leaf pruning
# preserves the entire trace polytope, not just feasibility.
catalog = []
start = time.monotonic()
for n in range(1, 12):
    hosts = planar = reduced_hosts = slots = 0
    for G in connected_hosts(n):
        hosts += 1
        ok, emb = nx.check_planarity(G)
        if not ok:
            continue
        planar += 1
        deg = dict(G.degree())
        leaves = {v for v in G if deg[v] <= 1}
        spare = sorted(v for v in G if deg[v] < 3)
        if len(leaves) > 3 or sum(3 - deg[v] for v in spare) < 3:
            continue
        triples = [t for t in it.combinations_with_replacement(spare, 3)
                   if leaves.issubset(t) and all(t.count(v) + deg[v] <= 3 for v in set(t))]
        if not triples:
            continue
        seen_halfedges = set()
        faces = []
        for v in G:
            for w in G[v]:
                if (v, w) not in seen_halfedges:
                    faces.append(set(emb.traverse_face(v, w, seen_halfedges)))
        cofacial = {}
        kept = []
        for t in triples:
            s = frozenset(t)
            if s not in cofacial:
                if len(s) == 1 or any(s <= f for f in faces):
                    cofacial[s] = True
                else:
                    H = G.copy()
                    H.add_edges_from((n, v) for v in s)
                    cofacial[s] = nx.check_planarity(H)[0]
            if cofacial[s]:
                kept.append(t)
        if kept:
            reduced_hosts += 1
            slots += len(kept)
            catalog.append((adjacency(G), kept))
    print("order, connected, planar, leaf-reduced hosts, unordered slot multisets:",
          n, hosts, planar, reduced_hosts, slots, "seconds", round(time.monotonic()-start, 1),
          flush=True)
with (work / "catalog.pkl").open("xb") as f:
    pickle.dump(catalog, f)
print("catalog saved", len(catalog), sum(len(ts) for _, ts in catalog), flush=True)
```
