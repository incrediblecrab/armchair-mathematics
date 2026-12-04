```python
from collections import Counter, defaultdict
from functools import lru_cache
from itertools import combinations
from math import prod
from time import monotonic
import networkx as nx
import numpy as np

# Reconstruct candidates rather than assume the 124 adjacency matrices are available.
# Equal open blue neighborhoods are twin classes. Their quotient is itself maximal
# triangle-free. Enumerate small quotients first; do not assume they cover all 124.
start = monotonic()
deadline = start + 255

def bits(s):
    while s:
        b = s & -s
        yield b.bit_length() - 1
        s ^= b

def rows(G):
    return tuple(sum(1 << j for j in G[i]) for i in range(len(G)))

def graph(Q):
    G = nx.empty_graph(len(Q))
    G.add_edges_from((i, j) for i, s in enumerate(Q) for j in bits(s) if i < j)
    return G

def maximal_tf(Q):
    return all(bool(Q[i] & Q[j]) != bool(Q[i] & (1 << j))
               for i, j in combinations(range(len(Q)), 2))

def extensions(Q):
    # Delete one vertex of an MTF graph and saturate: only edges among its
    # former neighbors can be added. Invert that operation for every neighbor set.
    n = len(Q)
    full = (1 << n) - 1
    for S in range(1, full + 1):
        outside = full ^ S
        if any(not (Q[t] & S) for t in bits(outside)):
            continue
        new = tuple(((q & outside) | (1 << n)) if S >> i & 1 else q
                    for i, q in enumerate(Q)) + (S,)
        if all((new[s] >> t & 1) or (new[s] & new[t])
               for s in bits(S) for t in bits(outside)):
            yield new

def next_catalogue(prev):
    buckets = defaultdict(list)
    result = []
    for Q in prev:
        for A in extensions(Q):
            deg = [s.bit_count() for s in A]
            sig = tuple(sorted((deg[i], tuple(sorted(deg[j] for j in bits(s))))
                               for i, s in enumerate(A)))
            G = graph(A)
            if not any(nx.is_isomorphic(G, H) for H in buckets[sig]):
                buckets[sig].append(G)
                result.append(A)
    return result

@lru_cache(None)
def compositions(total, k):
    if not 1 <= k <= total:
        return np.empty((0, k), dtype=np.int16)
    return np.array([np.diff((0,) + cuts + (total,))
                     for cuts in combinations(range(1, total), k - 1)],
                    dtype=np.int16)

# Exact local order obstruction: 11 blue-isolated vertices and two independent
# blue edges on 15 vertices. Deleting any endpoint leaves a 13-clique + outsider.
path = tuple(x for t in range(7) for x in (t, 13-t))
traversals = (path, tuple(13-x for x in path))
edges = [{tuple(sorted(e)) for e in zip(p, p[1:])} for p in traversals]
shared = edges[0] & edges[1]
assert shared == {(i, 13-i) for i in range(7)}
orders15 = survivors15 = 0
for ends in combinations(range(15), 4):
    for mate in ends[1:]:
        e = (ends[0], mate)
        f = tuple(i for i in ends if i not in e)
        orders15 += 1
        if all(tuple(t - int(t > d) for t in other) in shared
               for deleted, other in ((e, f), (f, e)) for d in deleted):
            survivors15 += 1
print("K15 two-disjoint-blue-edge local screen:", orders15, "orders modulo twins and edge symmetries;",
      survivors15, "survive", flush=True)
assert survivors15 == 0

def profiles(Q):
    m = len(Q)
    G = graph(Q)
    g6 = nx.to_graph6_bytes(G, header=False).strip().decode()
    autom = [tuple(f[i] for i in range(m))
             for f in nx.isomorphism.GraphMatcher(G, G).isomorphisms_iter()]
    ind = [tuple(c) for c in nx.find_cliques(nx.complement(G))]
    mat = np.array([[(s >> j) & 1 for j in range(m)] for s in Q], dtype=np.int16)
    seen_anchors, valid = set(), set()
    for x in range(m):
        for y in bits(Q[x]):
            if (x, y) in seen_anchors:
                continue
            seen_anchors.update((p[x], p[y]) for p in autom)
            # A blue (13,12) edge has disjoint neighborhoods totaling 25.
            A, B = tuple(bits(Q[x])), tuple(bits(Q[y]))
            D = tuple(sorted(set(range(m)).difference(A, B)))
            parts = (A, B, D)
            pools = [compositions(t, len(part)) for t, part in zip((13, 12, 7), parts)]
            sizes = list(map(len, pools))
            for lo in range(0, prod(sizes), 16384):
                if monotonic() >= deadline:
                    raise TimeoutError
                ids = np.arange(lo, min(lo + 16384, prod(sizes)), dtype=np.int64)
                idx = (ids // (sizes[1]*sizes[2]), ids // sizes[2] % sizes[1], ids % sizes[2])
                W = np.empty((len(ids), m), dtype=np.int16)
                for part, pool, ix in zip(parts, pools, idx):
                    W[:, part] = pool[ix]
                deg = W @ mat
                ok = (deg.max(axis=1) == 13) & ((W * deg).sum(axis=1) == 388)
                W, deg = W[ok], deg[ok]
                if not len(W):
                    continue
                high = (deg == 13).astype(np.int16)
                W = W[((high @ mat) * high).sum(axis=1) == 0]
                for c in ind:
                    W = W[W[:, c].sum(axis=1) <= 13]
                    if not len(W):
                        break
                for a in map(tuple, W.tolist()):
                    valid.add(min(tuple(a[i] for i in p) for p in autom))

    outcomes = []
    for w in sorted(valid):
        cliques = [c for c in ind if sum(w[i] for i in c) == 13]
        obstructed = False
        for c in cliques:
            single = []
            for t in range(m):
                if t not in c and sum(w[i] for i in c if Q[t] >> i & 1) == 1:
                    single.extend([t] * w[t])
            if any(not (Q[t] >> u & 1) for t, u in combinations(single, 2)):
                # Their two neighbors in c must be distinct, since alpha <= 13.
                obstructed = True
                break
        outcomes.append((w, len(cliques), int(obstructed)))
    if outcomes:
        print("BLUE QUOTIENT", repr(g6),
              "profiles (multiplicities, number of red 13-cliques, local exclusion):",
              outcomes, flush=True)
    return len(valid), sum(o[-1] for o in outcomes)

atlas = defaultdict(list)
for G in nx.graph_atlas_g():
    if 2 <= len(G) <= 7:
        Q = rows(G)
        if maximal_tf(Q):
            atlas[len(G)].append(Q)
found = excluded = 0
try:
    for m in range(2, 12):
        if monotonic() >= deadline:
            raise TimeoutError
        cat = atlas[m] if m <= 7 else next_catalogue(cat)
        twinfree = [Q for Q in cat if len(set(Q)) == m]
        count = Counter()
        for Q in twinfree:
            n, ex = profiles(Q)
            count.update({"profiles": n, "excluded": ex})
            found += n
            excluded += ex
        print("complete quotient order", m, "MTF", len(cat), "twin-free", len(twinfree),
              dict(count), "cumulative", (found, excluded), flush=True)
        if found == 124:
            break
except TimeoutError:
    print("Enumeration budget reached; unfinished quotient orders are NOT exclusions.")
print("Distinct reconstructed:", found, "of 124 reported;",
      "ruled out by clique-plus-outsider screen:", excluded,
      "remaining reconstructed graphs requiring further order search:", found-excluded)
```
