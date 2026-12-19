```python
from collections import Counter
from itertools import combinations
import networkx as nx

def experiment(k, t):
    # Vertex c*k+j has label j in clique c; A cliques precede B cliques.
    n = 2*k*t
    V = range(n)
    internal = {(c*k+i, c*k+j) for c in range(2*t)
                for i in range(k) for j in range(k) if i != j}
    def matching(c, d):
        return {(c*k+j, d*k+j) for j in range(k)}
    ring = set().union(*(matching(c, (c+1) % (2*t)) for c in range(2*t)))
    chords = set().union(*(matching(c, c+t) for c in range(t)))
    seam = matching(t-1, t)
    arcs = internal | ring | chords
    full = (1 << n) - 1
    survivors = [full ^ sum(1 << v for v in S)
                 for s in range(k) for S in combinations(V, s)]

    def adjacency(edges):
        out, inc = [0]*n, [0]*n
        for u, v in edges:
            out[u] |= 1 << v
            inc[v] |= 1 << u
        return out, inc

    def reaches_all(rows, alive):
        todo = seen = alive & -alive
        while todo and seen != alive:
            x = todo & -todo
            new = rows[x.bit_length()-1] & alive & ~seen
            todo = (todo ^ x) | new
            seen |= new
        return seen == alive

    def first_blocker(out, inc):
        for alive in survivors:
            if not (reaches_all(out, alive) and reaches_all(inc, alive)):
                return full ^ alive
        return None

    out, inc = adjacency(arcs)
    deg = [(inc[v].bit_count(), out[v].bit_count()) for v in V]
    heavy = {(u,v) for u,v in arcs if deg[u][1] > k and deg[v][0] > k}
    q = sum(deg[u][1] == deg[v][0] == k for u,v in arcs)
    p = sum(min(pair) > k for pair in deg)
    J = deg.count((k,k))
    F = nx.Graph()
    F.add_nodes_from((0,u) for u in V if deg[u][1] > k)
    F.add_nodes_from((1,v) for v in V if deg[v][0] > k)
    F.add_edges_from(((0,u),(1,v)) for u,v in heavy)
    components = sorted(Counter(map(len, nx.connected_components(F))).items())

    intact = first_blocker(out, inc)
    nochords = first_blocker(*adjacency(arcs - chords))
    noseam = first_blocker(*adjacency(arcs - seam))
    removable, blockers = set(), {}
    for u,v in sorted(arcs):
        out[u] ^= 1 << v
        inc[v] ^= 1 << u
        witness = first_blocker(out, inc)
        if witness is None:
            removable.add((u,v))
        else:
            blockers[u,v] = witness
        out[u] ^= 1 << v
        inc[v] ^= 1 << u

    print(f"k={k} t={t} n={n} m={len(arcs)} E={len(arcs)-k*n} "
          f"degree_pairs={dict(sorted(Counter(deg).items()))} p={p} J={J} q={q} "
          f"h={len(heavy)} U={len(removable)} critical={len(blockers)} "
          f"critical_heavy={len(heavy-removable)}")
    print(f"  deletion_sets={len(survivors)} "
          f"strong[intact,without_all_chords,without_whole_seam]="
          f"{[w is None for w in (intact,nochords,noseam)]} "
          f"removable=heavy=chords+seam:{removable == heavy == chords|seam} "
          f"forest={nx.is_forest(F)} components(size,count)={components} "
          f"first_blocker_sizes={dict(Counter(w.bit_count() for w in blockers.values()))}")
    if (k,t) == (3,2):
        print("  out_masks:", out)
        print("  removable:", sorted(removable))
        print("  sample critical arc and deleted vertices:",
              next(((u,v), [x for x in V if w >> x & 1])
                   for (u,v),w in blockers.items()))
    print(flush=True)

for k,t in [(3,2),(3,3),(3,4),(3,5),(3,6),(4,2),(4,3),(4,4),(5,2)]:
    experiment(k,t)
```
