```python
from collections import Counter, defaultdict
from itertools import combinations
import networkx as nx
import numpy as np

def edges(rows):
    return [(u, v) for u in range(len(rows)) for v in range(u + 1, len(rows))
            if rows[u] & (1 << v)]

# Two-switches connect all simple realizations of a fixed degree sequence.
# Include disconnected intermediates; quotient only by exact isomorphism.
bases, seen, buckets = [], set(), defaultdict(list)

def register(rows):
    if rows in seen:
        return
    seen.add(rows)
    A = np.array([[(r >> j) & 1 for j in range(12)] for r in rows], dtype=np.int64)
    P = A @ A
    diagonals = []
    for length in range(3, 9):
        P = P @ A
        diagonals.append(P.diagonal().tolist())
    colors = list(zip(*diagonals))
    bucket = buckets[tuple(sorted(colors))]
    G = nx.Graph()
    G.add_nodes_from((i, {"c": c}) for i, c in enumerate(colors))
    G.add_edges_from(edges(rows))
    if any(nx.is_isomorphic(G, H, node_match=lambda x, y: x["c"] == y["c"])
           for H in bucket):
        return
    bucket.append(G)
    bases.append((rows, G))

register(tuple((15 << (4 * (i // 4))) ^ (1 << i) for i in range(12)))  # Three K4s
index = 0
while index < len(bases):
    rows, _ = bases[index]
    index += 1
    for (a, b), (c, d) in combinations(edges(rows), 2):
        if len({a, b, c, d}) != 4:
            continue
        for x, y in ((c, d), (d, c)):
            if (rows[a] >> x) & 1 or (rows[b] >> y) & 1:
                continue
            s = list(rows)
            for u, v in ((a, b), (x, y), (a, x), (b, y)):
                s[u] ^= 1 << v
                s[v] ^= 1 << u
            register(tuple(s))

def min_edge_cut(rows):
    # Take the nonempty side not containing vertex 11.
    cut = [0] * (1 << 11)
    for s in range(1, len(cut)):
        bit = s & -s
        t = s ^ bit
        cut[s] = cut[t] + 3 - 2 * (rows[bit.bit_length() - 1] & t).bit_count()
    return min(cut[1:])

def component(adj, allowed):
    todo = found = allowed & -allowed
    while todo:
        bit = todo & -todo
        new = adj[bit.bit_length() - 1] & allowed & ~found
        todo = (todo ^ bit) | new
        found |= new
    return found

base_census = Counter()
pair_results = Counter()
potential_hist = Counter()
survivors = []
connected_cores = matchings = 0
full = (1 << 18) - 1
alive_masks = [full ^ (1 << u) ^ (1 << v) for u, v in combinations(range(18), 2)]

for rows, G in bases:
    lam = min_edge_cut(rows)
    base_census[lam] += 1
    if lam != 3:
        continue
    E = edges(rows)
    eid = {e: i for i, e in enumerate(E)}
    tree = [(p, v, eid[tuple(sorted((p, v)))]) for p, v in nx.bfs_edges(G, 0)]
    chords = sorted(set(range(18)) - {i for p, v, i in tree})
    assert len(chords) == 7
    incident = [0] * 12
    for i, (u, v) in enumerate(E):
        incident[u] |= 1 << i
        incident[v] |= 1 << i
    line = [(incident[u] | incident[v]) ^ (1 << i) for i, (u, v) in enumerate(E)]
    distinct = set()

    for z in range(128):
        incoming = [0] * 12
        for j, i in enumerate(chords):
            incoming[E[i][(z >> j) & 1]] |= 1 << i
        for p, v, i in reversed(tree):
            head = v if incoming[v].bit_count() % 2 else p
            incoming[head] |= 1 << i
        M = tuple(sorted(m for m in incoming if m))
        assert len(M) == 9 and all(m.bit_count() == 2 for m in M)
        assert sum(M) == full and M not in distinct
        distinct.add(M)
        matchings += 1

        B = line.copy()
        for m in M:
            a = m & -m
            b = m ^ a
            B[a.bit_length() - 1] ^= b
            B[b.bit_length() - 1] ^= a
        assert all(r.bit_count() == 3 for r in B)

        separable = set()
        core_connected = True
        for alive in alive_masks:
            part = component(B, alive)
            if part == alive:
                pair_results[(16,)] += 1
                continue
            core_connected = False
            remaining, sizes = alive, []
            while remaining:
                sizes.append(part.bit_count())
                separable.update(m for m in M if (m & alive) == m and (m & part) not in (0, m))
                remaining ^= part
                if remaining:
                    part = component(B, remaining)
            pair_results[tuple(sorted(sizes))] += 1
        connected_cores += core_connected
        potential_hist[len(separable)] += 1
        if len(separable) == 9:
            survivors.append((E, M))
    assert len(distinct) == 128

print("Nonisomorphic cubic bases by exact edge connectivity:", sorted(base_census.items()))
print("Eligible base/matching cases:", matchings)
print("Pair deletions by bidirected component sizes:", sorted(pair_results.items()))
print("Matchings by number of matched pairs separable with both ends alive:", sorted(potential_hist.items()))
print("Matchings surviving criticality filter:", len(survivors))
print("Orientation assignments certified strongly 3-connected by the core:", 512 * connected_cores)
print("Orientation assignments requiring directed bridge tests:", 512 * len(survivors))
if survivors:
    print("First survivor (ordered base edges, matched-pair bitmasks):", survivors[0])
```
