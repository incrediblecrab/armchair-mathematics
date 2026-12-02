```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, prod
import networkx as nx

P = 998244353
points = (3, 243)
radii = (1, 2, 3, 4)

def matching_vector(m, edges):
    masks = [(1 << u) | (1 << v) for u, v in edges]
    counts = [0] * (m // 2 + 1)

    def visit(start, used, k):
        counts[k] += 1
        for i in range(start, len(masks)):
            if not (used & masks[i]):
                visit(i + 1, used | masks[i], k + 1)

    visit(0, 0, 0)
    return tuple(counts)

def partition_counts(m, edges, matching):
    adj = [[] for _ in range(m)]
    for u, v in edges:
        adj[u].append(v)
        adj[v].append(u)
    parent = [-1] * m
    order = [0]
    for v in order:
        for u in adj[v]:
            if u != parent[v]:
                parent[u] = v
                order.append(u)
    post = order[:0:-1]
    size = [1] * m
    closed = []
    counts = Counter()

    def visit(i):
        if i == len(post):
            counts[tuple(sorted((*closed, size[0]), reverse=True))] += 1
            return
        v = post[i]
        p, s = parent[v], size[v]
        # Cut: the component at v is final. Retain: merge it into p.
        closed.append(s)
        visit(i + 1)
        closed.pop()
        size[p] += s
        visit(i + 1)
        size[p] -= s

    visit(0)
    by_length = Counter()
    for part, count in counts.items():
        by_length[len(part)] += count
    assert all(by_length[k] == comb(m - 1, k - 1) for k in range(1, m + 1))
    assert all(counts[(2,) * k + (1,) * (m - 2*k)] == value
               for k, value in enumerate(matching))
    return counts

W = {}
for q in points:
    h = [None] + [pow((1 - pow(q, k, P)) % P, -1, P) for k in range(1, 66)]
    for r in radii:
        for j in range(1, 14):
            b = r * j
            W[q, r, j] = sum((-1)**i * comb(b, i) * pow(h[1], b-i, P) * h[j+i]
                             for i in range(b + 1)) % P

@cache
def signed_weight(part, q, r):
    return ((-1)**(sum(part) - len(part)) * prod(W[q, r, j] for j in part)) % P

best = None
survivors = []
for m, expected in [(10, 106), (11, 235), (12, 551), (13, 1301)]:
    groups = defaultdict(list)
    for tree in nx.nonisomorphic_trees(m):
        edges = tuple(sorted((min(u, v), max(u, v)) for u, v in tree.edges()))
        groups[matching_vector(m, edges)].append(edges)
    assert sum(map(len, groups.values())) == expected
    nonsingle = {k: g for k, g in groups.items() if len(g) > 1}
    support_hist = Counter()
    zeros = {r: [0, 0, 0] for r in radii}
    certificate = 1

    for matching, cores in nonsingle.items():
        tables = {E: partition_counts(m, E, matching) for E in cores}
        for A, B in combinations(sorted(cores), 2):
            a, b = tables[A], tables[B]
            diff = {part: a[part] - b[part] for part in a.keys() | b.keys()
                    if a[part] != b[part]}
            support_hist[len(diff)] += 1
            residues = []
            for r in radii:
                x, y = (sum(d * signed_weight(part, q, r) for part, d in diff.items()) % P
                        for q in points)
                residues.append((x, y))
                zeros[r][0] += (x == 0)
                zeros[r][1] += (y == 0)
                zeros[r][2] += (x == y == 0)
                if x == y == 0:
                    survivors.append((m, r, A, B))
                certificate = certificate * pow(x or y, 2, P) % P
            key = (len(diff), m, A, B)
            if best is None or key < best[0]:
                best = (key, matching, sorted(diff.items()), residues)

    pairs = sum(support_hist.values())
    assert pairs == sum(comb(len(g), 2) for g in nonsingle.values())
    s = min(support_hist)
    print("m, all cores, nonsingle groups, cores in them, pairs, tests:",
          m, expected, len(nonsingle), sum(map(len, nonsingle.values())), pairs, 4*pairs)
    print("min support, pairs attaining it:", s, support_hist[s])
    print("zero counts (at 3, at 243, at both) by r:", zeros)
    print("product of squared first-nonzero residuals modulo P:", certificate, flush=True)

(s, m, A, B), matching, diff, residues = best
print("Global minimum support:", s, "core order:", m, "matching vector:", matching)
print("A:", A)
print("B:", B)
print("Unmatched partitions with unsigned-count differences N_A - N_B:", diff)
print("Signed full specialization differences (at 3, at 243) by r:", dict(zip(radii, residues)))
print("Two-point survivors (m, r, A, B):", survivors)
```
