```python
import sys
sys.path.insert(0, "/tmp/heptaflip_wd_z0cu2")
import flip
import networkx as nx
from collections import defaultdict
from itertools import combinations
from random import Random

def certificate(fs):
    E = flip.validate(fs)
    n = max(map(max, fs)) + 1
    t = (n - 2) // 5
    assert (n, len(E), len(fs)) == (5*t+2, 7*t, 2*t)
    A = flip.adjacency(n, E)
    assert not flip.short_cycle(A)  # A heptagonal face witnesses equality.
    faces_at = defaultdict(list)
    for i, f in enumerate(fs):
        for e in flip.rim(f):
            faces_at[e].append(i)
    dual = nx.Graph()
    representatives = {}
    for e, ij in sorted(faces_at.items()):
        assert len(ij) == 2 and ij[0] != ij[1]
        key = tuple(sorted(ij))
        representatives.setdefault(key, e)
        dual.add_edge(*key)
    matching = nx.max_weight_matching(dual, maxcardinality=True)
    B = sorted(representatives[tuple(sorted(pair))] for pair in matching)
    assert len(B) == t and all(len(flip.rim(f).intersection(B)) == 1 for f in fs)
    H = nx.Graph()
    H.add_nodes_from(range(n))
    H.add_edges_from(E.difference(B))
    assert nx.is_bipartite(H)
    Z = sorted({u for u,v in B})
    H.remove_nodes_from(Z)
    c = nx.bipartite.color(H)
    I = set()
    for comp in nx.connected_components(H):
        sides = [{v for v in comp if c[v] == j} for j in (0,1)]
        I.update(max(sides, key=len))
    assert len(I) >= 2*t+1 and not any(u in I and v in I for u,v in E)
    alpha = flip.independent(A).bit_count()
    assert len(I) <= alpha
    return alpha, B, Z, sorted(I)

def next_root(fs, visited, rng):
    n = max(map(max, fs)) + 1
    t = (n-2)//5
    E = flip.validate(fs)
    ops = flip.options(fs)
    pairs = [(a,b) for a,b in combinations(range(len(ops)), 2)
             if set(ops[a][:2]).isdisjoint(ops[b][:2])]
    rng.shuffle(pairs)
    best = None
    for a,b in pairs:
        _,_,_,ma,pa = ops[a]
        _,_,_,mb,pb = ops[b]
        base = E - ma - mb
        if pa & pb or base & (pa|pb):
            continue
        out = base | pa | pb
        A = flip.adjacency(n, out)
        if flip.short_cycle(A):
            continue
        G = nx.Graph()
        G.add_edges_from(out)
        if any(nx.is_isomorphic(G,P) for P in visited):
            continue
        val = flip.independent(A).bit_count()
        if best is None or val < best[0]:
            best = (val, flip.faces_after(fs,ops,(a,b)), G)
        if val == 2*t+1:
            break
    assert best is not None
    return best[1], best[2]

rng = Random(107)
for t in range(3,8):
    fs = flip.seed(t)
    seed_edges = flip.validate(fs)
    visited = [nx.Graph(list(seed_edges))]
    rows = []
    for step in range(1,4):
        fs, G = next_root(fs,visited,rng)
        visited.append(G)
        alpha,B,Z,I = certificate(fs)
        status,stats = flip.search(fs,10)
        rows.append((step,alpha,len(I),status))
        if t == 3 and step == 1:
            E = flip.validate(fs)
            print("Changed t=3 root: removed from seed",sorted(seed_edges-E),
                  "added",sorted(E-seed_edges),"odd girth",7,"alpha",alpha,
                  "bipartizing edges",B,"deleted endpoints",Z,"independent set",I,
                  flush=True)
        if status == "HIT":
            print(stats,flush=True)
            raise AssertionError("Inconsistent with the bipartization bound")
    print("t",t,"(successive coordinated move, alpha, witnessed size, joint search):",
          rows,flush=True)
```
