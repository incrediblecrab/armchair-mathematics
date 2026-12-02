```python
from itertools import combinations
from collections import Counter, defaultdict
import networkx as nx
import numpy as np

# Central vertices are 0..3. Leaf i has (a,b,p,q) = (4i,4i+1,4i+2,4i+3).
V = tuple(range(16))
G = nx.Graph()
for i in range(4):
    G.add_edges_from(combinations(range(4*i, 4*i+4), 2))
for i in range(1, 4):
    a, b = 4*i, 4*i+1
    G.remove_edges_from([(0, i), (a, b)])
    G.add_edges_from([(0, a), (i, b)])
assert all(G.degree(v) == 3 for v in V)
deletions = [s for k in range(3) for s in combinations(V, k)]

def partitions(H):
    comps = [sum(1 << v for v in C) for C in nx.connected_components(H)]
    active = sum(comps)
    for mask in range(1, (1 << len(comps))-1):
        L = sum(c for j, c in enumerate(comps) if mask >> j & 1)
        yield L, active ^ L

def crossing(L, R):
    return np.array([bool((L >> u) & (R >> v) & 1) for u in V for v in V])

# Index all cuts after S by whether they have zero or one outgoing
# skeleton arc. Cuts with more cannot witness any single arc deletion.
zero, single = [], defaultdict(list)
for S in deletions:
    H = G.copy()
    H.remove_nodes_from(S)
    zero.extend(crossing(L, R) for L, R in partitions(H))
    for u, v in list(nx.bridges(H)):
        H.remove_edge(u, v)
        for L, R in partitions(H):
            if (L >> u) & (R >> v) & 1:
                single[u, v].append(crossing(L, R))
            if (L >> v) & (R >> u) & 1:
                single[v, u].append(crossing(L, R))
        H.add_edge(u, v)

from itertools import permutations
P = np.array(list(permutations(range(4))), dtype=np.int32)
rest = np.indices((24, 24, 24)).reshape(3, -1).T
existing = np.array([G.has_edge(u, v) for u in V for v in V])
masks = np.arange(1 << 16, dtype=np.int32)
heavy = np.full(len(masks), 8, dtype=np.int32)
for u, v in G.edges:
    heavy += ((masks >> u) ^ (masks >> v)) & 1
pop = np.array([m.bit_count() for m in range(256)])
print("deletion sets:", len(deletions), "ordered cuts with zero skeleton exits:", len(zero))

def check_representative(M):
    D = nx.DiGraph(G)
    D.add_edges_from(M)
    assert D.number_of_edges() == 56
    assert Counter((D.in_degree(v), D.out_degree(v)) for v in V) == {(3,4):8, (4,3):8}
    assert all(nx.is_strongly_connected(D.subgraph(set(V)-set(S))) for S in deletions)
    cert = {}
    for u, v in list(D.edges):
        D.remove_edge(u, v)
        for S in deletions:
            if u not in S and v not in S and not nx.has_path(D.subgraph(set(V)-set(S)), u, v):
                cert[u, v] = S
                break
        D.add_edge(u, v)
    print("representative matching:", M)
    print("matching witnesses (None = removable):", [cert.get(e) for e in M])
    print("critical arcs out of 56:", len(cert), "removable:", sorted(set(D.edges)-cert.keys()))
    if len(cert) == 56:
        print("all witnesses:", sorted(cert.items()))
    return sum(e in cert for e in M), len(cert)

first = [(0,1), (1,2), (2,3), (3,0)]
for name, second in [
    ("reverse", [(0,3), (3,2), (2,1), (1,0)]),
    ("alternate", [(0,2), (2,1), (1,3), (3,0)]),
]:
    slots = Counter()
    arcs = []
    for i, j in first + second:
        arcs.append((i, slots[i], j, slots[j]))
        slots.update((i, j))
    assert list(slots.values()) == [4]*4
    hist, full_hist, heavy_hist = Counter(), Counter(), Counter()
    best, representative = (-1, -1), None

    for c in range(24):
        idx = np.column_stack((np.full(len(rest), c), rest))
        U = np.column_stack([4*i + P[idx[:, i], a] for i,a,j,b in arcs])
        W = np.column_stack([4*j + P[idx[:, j], b] for i,a,j,b in arcs])
        codes = 16*U + W
        legal = ~existing[codes].any(axis=1)
        codes, U = codes[legal], U[legal]
        if not len(codes):
            continue
        sender = (1 << U).sum(axis=1)
        h = heavy[sender]
        for x, n in zip(*np.unique(h, return_counts=True)):
            heavy_hist[int(x)] += int(n)
        assert np.all(h > 15)  # 16 active heavy-graph copies; none can be a forest.

        strong = np.ones(len(codes), dtype=bool)
        witnessed = np.zeros(len(codes), dtype=np.uint8)
        for table in zero:
            exits = np.packbits(table[codes], axis=1, bitorder="little")[:, 0]
            strong &= exits != 0
            unique = pop[exits] == 1
            witnessed[unique] |= exits[unique]
        codes, score = codes[strong], pop[witnessed[strong]]
        for x, n in zip(*np.unique(score, return_counts=True)):
            hist[int(x)] += int(n)
        if not len(codes):
            continue
        top = int(score.max())
        row = codes[score.argmax()]
        key = (top, -1)
        if top == 8:
            finalists = codes[score == 8]
            critical = np.full(len(finalists), 8)
            for tables in single.values():
                essential = np.zeros(len(finalists), dtype=bool)
                for table in tables:
                    essential |= ~table[finalists].any(axis=1)
                critical += essential
            for x, n in zip(*np.unique(critical, return_counts=True)):
                full_hist[int(x)] += int(n)
            row = finalists[critical.argmax()]
            key = (8, int(critical.max()))
        if key > best:
            best, representative = key, [divmod(int(z), 16) for z in row]

    print("\n", name, "labelled:", 24**4, "legal:", sum(heavy_hist.values()),
          "heavy-edge range:", (min(heavy_hist), max(heavy_hist)), "forest survivors: 0")
    print("strong:", sum(hist.values()), "critical matching arcs -> assignments:", sorted(hist.items()))
    print("all-eight cases, total critical arcs -> assignments:", sorted(full_hist.items()))
    if representative is not None:
        m, t = check_representative(representative)
        assert m == best[0] and (m != 8 or t == best[1])
```
