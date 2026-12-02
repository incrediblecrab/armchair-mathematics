```python
from functools import cache, lru_cache
from itertools import combinations
from math import comb

import networkx as nx
import numpy as np

p = 998244353
mod = np.uint64(p)
assert 16 * (p - 1)**2 < 2**64  # Every dot product and convolution fits.

def orbit_reps(H):
    adj = [tuple(H[v]) for v in range(len(H))]

    @cache
    def rooted(v, parent):
        return tuple(sorted(rooted(w, v) for w in adj[v] if w != parent))

    reps = {}
    for v in range(len(H)):
        reps.setdefault(rooted(v, -1), v)
    rooted.cache_clear()
    return tuple(reps), tuple(reps.values())

def evaluator(q):
    moments = np.array([0] + [pow(1 - pow(q, j, p), -1, p)
                              for j in range(1, 33)], dtype=np.uint64)
    one = np.array([1], dtype=np.uint64)

    def row(t):  # Coefficients of B_t(z)/z in ascending degree.
        if not t:
            return one
        a = factor(t[0])
        for child in t[1:]:
            a = np.convolve(a, factor(child)) % mod
        return a

    @lru_cache(maxsize=16384)
    def factor(t):
        a = row(t)
        f = np.empty(a.size + 1, dtype=np.uint64)
        f[0] = (a @ moments[1:a.size + 1]) % mod
        f[1:] = (mod - a) % mod
        return f

    @cache
    def kernel(n):
        d = np.arange(1, n + 1)
        return moments[d[:, None] + d]

    def gram(types):
        M = np.stack([row(t) for t in types])
        n = M.shape[1]
        totals = (M @ moments[1:n + 1]) % mod
        assert np.all(totals == totals[0])
        return (((M @ kernel(n)) % mod) @ M.T) % mod, int(totals[0])

    return gram

grams = {q: evaluator(q) for q in (3, 9)}

# Independently verify the join identity by inclusion-exclusion on actual edges.
def edge_sum(H, q):
    edges = list(H.edges())
    m = [0] + [pow(1 - pow(q, j, p), -1, p) for j in range(1, len(H) + 1)]
    total = 0
    for mask in range(1 << len(edges)):
        F = nx.empty_graph(len(H))
        F.add_edges_from(e for k, e in enumerate(edges) if mask >> k & 1)
        term = (-1)**mask.bit_count()
        for C in nx.connected_components(F):
            term = term * m[len(C)] % p
        total += term
    return total % p

H = nx.path_graph(5)
types, sites = orbit_reps(H)
J = nx.disjoint_union(H, H)
J.add_edge(0, 6)
for q, gram in grams.items():
    G, S = gram(types)
    assert (S*S - int(G[sites.index(0), sites.index(1)])) % p == edge_sum(J, q)

H = nx.path_graph(12)
types, sites = orbit_reps(H)
G, _ = grams[3](types)
print("P12 labeled 0--...--11, q=3: G01, G23 =",
      *(int(G[sites.index(i), sites.index(j)]) for i, j in [(0, 1), (2, 3)]))

@cache
def upper(r):
    return np.triu_indices(r, 1)

print("n hosts orbits off_diagonal_entries four_orbit_comparisons ties_at_3 ties_at_both",
      flush=True)
grand = [0]*6
for n, expected_hosts, expected_orbits in [
    (12, 551, 4766), (13, 1301, 12486), (14, 3159, 32973),
    (15, 7741, 87811), (16, 19320, 235381)
]:
    stats = [0]*6
    for H in nx.nonisomorphic_trees(n):
        types, sites = orbit_reps(H)
        r = len(types)
        G, _ = grams[3](types)
        I, J = upper(r)
        vals = G[I, J].tolist()
        stats[0] += 1
        stats[1] += r
        stats[2] += len(vals)
        stats[3] += 3*comb(r, 4)
        if len(set(vals)) == len(vals):
            continue
        buckets = {}
        for val, i, j in zip(vals, I.tolist(), J.tolist()):
            buckets.setdefault(val, []).append((i, j))
        G9 = None
        for val, pairs in buckets.items():
            for (i, j), (k, l) in combinations(pairs, 2):
                if len({i, j, k, l}) != 4:
                    continue
                stats[4] += 1
                if G9 is None:
                    G9, _ = grams[9](types)
                a, b = int(G9[i, j]), int(G9[k, l])
                stats[5] += int(a == b)
                print("TIE", n, "edges", sorted(H.edges()), "sites",
                      (sites[i], sites[j], sites[k], sites[l]),
                      "q3", val, "q9", (a, b), flush=True)
    assert stats[:2] == [expected_hosts, expected_orbits]
    print(n, *stats, flush=True)
    grand = [a + b for a, b in zip(grand, stats)]
print("TOTAL", *grand, flush=True)
```
