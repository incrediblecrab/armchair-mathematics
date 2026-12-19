```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations
from math import comb, factorial, prod

import networkx as nx
import numpy as np

p = 998244353

def stable_evaluator(q):
    inv = [0] + [pow(1 - pow(q, k, p), -1, p) for k in range(1, 38)]

    def factor(t):
        # t is a sorted tuple of rooted branches. f represents F_t(z)/z.
        f = [1]
        for child in t:
            b = cached_factor(child)
            h = [0] * (len(f) + len(b) - 1)
            for i, x in enumerate(f):
                for j, y in enumerate(b):
                    h[i + j] += x * y
            f = [x % p for x in h]
        value = sum(x * inv[k] for k, x in enumerate(f, 1)) % p
        return (value,) + tuple(-x for x in f)  # P_t - F_t(z)

    cached_factor = cache(factor)
    return lambda t: factor(t)[0]

ps3 = stable_evaluator(3)
ps9 = stable_evaluator(9)

@cache
def rooted_aut(t):
    return prod(rooted_aut(b) for b in t) * prod(factorial(m) for m in Counter(t).values())

def rooted_plan(g, u, parent, index):
    return (index.get(u, -1), tuple(rooted_plan(g, v, u, index) for v in g[u] if v != parent))

def tree_code(plan, mask):
    i, children = plan
    branches = [tree_code(b, mask) for b in children]
    if i >= 0 and mask is not None:
        branches.extend([()] * (2 + ((mask >> i) & 1)))
    return tuple(sorted(branches))

def rebuild(record):
    c, neighborhoods, mask = record
    g = nx.Graph()
    for j, B in enumerate(neighborhoods, c):
        g.add_edges_from((i, j) for i in range(c) if B & (1 << i))
    return tree_code(rooted_plan(g, 0, None, {i: i for i in range(c)}), mask)

buckets = defaultdict(list)
all_values = defaultdict(list)
skeleton_counts = Counter()
tree_counts = Counter()

for c in (7, 8):
    subsets = np.arange(1 << c, dtype=np.uint16)
    sizes = np.array([a.bit_count() for a in range(1 << c)], dtype=np.uint16)
    extra = sizes[subsets[:, None] & subsets[None, :]]
    for d in (3, 4, 5):
        labelled = 0
        for g in nx.nonisomorphic_trees(c + d):
            colors = nx.bipartite.color(g)
            C = sorted(u for u in g if colors[u] == 0)
            if len(C) != c:
                C = sorted(u for u in g if colors[u] == 1)
            if len(C) != c:
                continue
            index = {u: i for i, u in enumerate(C)}
            D = sorted(set(g) - set(C))
            if min(g.degree(v) for v in D) < 2:
                continue

            B = tuple(sorted(sum(1 << index[u] for u in g[v]) for v in D))
            centers = nx.center(g)
            root = centers[0] if len(centers) == 1 else next(u for u in centers if u in index)
            plan = rooted_plan(g, root, None, index)
            skeleton_counts[c, d] += 1
            aut = rooted_aut(tree_code(plan, None))
            assert factorial(c) * factorial(d) % aut == 0
            labelled += factorial(c) * factorial(d) // aut

            base = 2 * sizes
            for b in B:
                base += ((subsets & b) == b)
            seen = set()
            for mask in range(1 << c):
                t = tree_code(plan, mask)
                if t in seen:
                    continue
                seen.add(t)
                tree_counts[c, d] += 1
                n = 3*c + d + mask.bit_count()
                f = base + extra[mask]
                assert int(f[-1]) == n - c < 32
                packed = (sizes << 10) | (f << 5) | f[::-1]
                signature = np.sort(packed[1:-1]).astype("<u2", copy=False).tobytes()
                rec = (c, B, mask)
                v = ps3(t)
                buckets[n, c, signature].append((rec, v))
                all_values[n, v].append(rec)

        # Bipartite Pruefer words: the length-(c-1) word must use every D label.
        expected = c**(d-1) * sum((-1)**j * comb(d, j) * (d-j)**(c-1) for j in range(d+1))
        assert labelled == expected, (c, d, labelled, expected)
        print("c,d,skeletons,unrooted decorated trees,labelled skeletons:",
              c, d, skeleton_counts[c, d], tree_counts[c, d], labelled, flush=True)

print("total trees, order range:", sum(tree_counts.values()),
      min(n for n, _ in all_values), max(n for n, _ in all_values))
print("bucket size -> number of buckets:", sorted(Counter(map(len, buckets.values())).items()))

pair_orders = Counter()
checksum = 1
examples = []
for (n, c, sig), entries in buckets.items():
    for (a, v), (b, w) in combinations(entries, 2):
        pair_orders[n, c] += 1
        checksum = checksum * (v-w)**2 % p
        examples.append((n, a, b, v, w))
print("within-signature pairs by (order,c):", sorted(pair_orders.items()))
print("within-signature pairs, product of squared q=3 differences mod p:", len(examples), checksum)
for row in sorted(examples)[:5]:
    print("restricted match (order, records, q=3 residues):", row)

ties3 = ties9 = 0
for (n, v), records in all_values.items():
    if len(records) < 2:
        continue
    values9 = []
    for rec in records:
        t = rebuild(rec)
        assert ps3(t) == v
        values9.append(ps9(t))
    for i, j in combinations(range(len(records)), 2):
        ties3 += 1
        if values9[i] == values9[j]:
            ties9 += 1
            print("NEEDS EXACT CLEARING:", n, records[i], records[j], v, values9[i])
print("all equal-order pairs tied at q=3 / at both q=3,9:", ties3, ties9)
```
