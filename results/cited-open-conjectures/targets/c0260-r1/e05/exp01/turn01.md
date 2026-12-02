```python
from collections import defaultdict, deque
from functools import cache
from itertools import combinations
from math import comb, factorial
from base64 import b64encode
import zlib
import networkx as nx
import numpy as np

# Independent count of labeled simple graphs with a specified degree sequence.
@cache
def labeled(ds):
    if not ds:
        return 1
    d, rest = ds[0], ds[1:]
    if d > len(rest) or sum(ds) % 2:
        return 0
    total = 0
    for inds in combinations(range(len(rest)), d):
        rem = list(rest)
        for i in inds:
            rem[i] -= 1
        if min(rem, default=0) >= 0:
            total += labeled(tuple(sorted((x for x in rem if x), reverse=True)))
    return total

all_counts = [labeled((3,) * n) for n in range(13)]
connected = [0] * 13
for n in range(1, 13):
    connected[n] = all_counts[n] - sum(
        comb(n - 1, k - 1) * connected[k] * all_counts[n - k]
        for k in range(1, n)
    )

def stamp(G):
    A = nx.to_numpy_array(G, nodelist=range(len(G)), dtype=np.int64)
    B = A @ A
    diagonals = []
    for _ in range(3, len(G) + 1):
        B = B @ A
        diagonals.append(B.diagonal().tolist())
    labels = list(zip(*diagonals))
    nx.set_node_attributes(G, dict(enumerate(labels)), "walk")
    return tuple(sorted(labels))

def same(G, H):
    if hasattr(nx, "vf2pp_is_isomorphic"):
        return nx.vf2pp_is_isomorphic(G, H, node_label="walk")
    return nx.is_isomorphic(G, H, node_match=lambda x, y: x["walk"] == y["walk"])

def census(n):
    seed = nx.circulant_graph(n, [1, n // 2])
    bins = defaultdict(list)
    bins[stamp(seed)].append(seed)
    q = deque([seed])
    while q:
        G = q.popleft()
        for (a, b), (c, d) in combinations(G.edges(), 2):
            if len({a, b, c, d}) != 4:
                continue
            for x, y in ((c, d), (d, c)):
                if G.has_edge(a, x) or G.has_edge(b, y):
                    continue
                H = G.copy()
                H.remove_edges_from(((a, b), (c, d)))
                H.add_edges_from(((a, x), (b, y)))
                if not nx.is_connected(H):
                    continue
                bucket = bins[stamp(H)]
                if not any(same(H, K) for K in bucket):
                    bucket.append(H)
                    q.append(H)
    return [G for bucket in bins.values() for G in bucket]

def edge(a, b):
    return min(a, b), max(a, b)

records = []
for n in (4, 6, 8, 10, 12):
    gs = census(n)
    mass = unordered = ordered = 0
    for G in gs:
        autos = list(nx.isomorphism.GraphMatcher(
            G, G, node_match=lambda x, y: x["walk"] == y["walk"]
        ).isomorphisms_iter())
        mass += factorial(n) // len(autos)
        eligible = {edge(a, b) for a, b in G.edges()} - {
            edge(a, b) for a, b in nx.bridges(G)
        }
        remaining = set(eligible)
        while remaining:
            a, b = min(remaining)
            remaining -= {edge(p[a], p[b]) for p in autos}
            unordered += 1
            ordered += 1 if any(p[a] == b and p[b] == a for p in autos) else 2
        records.append(nx.to_graph6_bytes(G, nodes=range(n), header=False).strip())
    assert mass == connected[n], (n, mass, connected[n])
    print("order, cubic types, exact labeled mass, nonbridge edge orbits, oriented orbits:",
          n, len(gs), mass, unordered, ordered, flush=True)

# A portable census for the SAT runs, independent of filesystem persistence.
payload = b"\n".join(sorted(records))
print("graph6_zlib_base64:", b64encode(zlib.compress(payload, 9)).decode())
```
