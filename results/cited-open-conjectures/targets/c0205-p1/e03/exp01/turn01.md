```python
from collections import defaultdict, Counter
from functools import lru_cache
from itertools import combinations
from math import comb, factorial
import operator
import networkx as nx

def bits(m):
    while m:
        b = m & -m
        yield b.bit_length() - 1
        m ^= b

def flood(rows, root, allowed):
    seen = front = 1 << root
    while front:
        nxt = 0
        for v in bits(front):
            nxt |= rows[v]
        front = nxt & allowed & ~seen
        seen |= front
    return seen

def signature(rows):
    # An invariant for bucketing only; every duplicate is tested by exact isomorphism.
    labels = []
    for v in range(len(rows)):
        seen = front = 1 << v
        layers = []
        while front:
            nxt = inside = 0
            for w in bits(front):
                nxt |= rows[w]
                inside += (rows[w] & front).bit_count()
            layers.append((front.bit_count(), inside))
            front = nxt & ~seen
            seen |= front
        labels.append(tuple(layers))
    return labels

def as_graph(rows, labels):
    g = nx.Graph()
    g.add_nodes_from((v, {"s": s}) for v, s in enumerate(labels))
    g.add_edges_from((u, v) for u, r in enumerate(rows) for v in bits(r) if u < v)
    return g

def cubic_reps(n):
    seed = nx.circular_ladder_graph(n // 2)
    start = tuple(sum(1 << v for v in seed[u]) for u in range(n))
    tested, reps, buckets = set(), [], defaultdict(list)
    def insert(rows):
        if rows in tested:
            return
        tested.add(rows)
        labels = signature(rows)
        bucket = buckets[tuple(sorted(labels))]
        g = as_graph(rows, labels)
        if not any(nx.is_isomorphic(g, h, node_match=operator.eq) for h in bucket):
            bucket.append(g)
            reps.append((rows, g))
    insert(start)
    for rows, _ in reps:
        edges = [(u, v) for u, r in enumerate(rows) for v in bits(r) if u < v]
        for (u, v), (x, y) in combinations(edges, 2):
            if len({u, v, x, y}) != 4:
                continue
            for a, b in ((x, y), (y, x)):
                if rows[u] >> a & 1 or rows[v] >> b & 1:
                    continue
                new = list(rows)
                for i, j in ((u, v), (x, y), (u, a), (v, b)):
                    new[i] ^= 1 << j
                    new[j] ^= 1 << i
                insert(tuple(new))
    return reps

@lru_cache(None)
def labeled_count(n1, n2, n3):
    # Count labeled simple realizations of one fixed residual-degree list.
    c = [0, n1, n2, n3]
    d = max((i for i in (1, 2, 3) if c[i]), default=0)
    if not d:
        return 1
    c[d] -= 1
    total = 0
    for a in range(min(c[1], d) + 1):
        for b in range(min(c[2], d - a) + 1):
            t = d - a - b
            if t <= c[3]:
                total += (comb(c[1], a) * comb(c[2], b) * comb(c[3], t)
                          * labeled_count(c[1]-a+b, c[2]-b+t, c[3]-t))
    return total

def aut_order(g):
    types, counts = [], []
    for c in nx.connected_components(g):
        h = g.subgraph(c).copy()
        for i, z in enumerate(types):
            if nx.is_isomorphic(h, z, node_match=operator.eq):
                counts[i] += 1
                break
        else:
            types.append(h)
            counts.append(1)
    result = 1
    for h, t in zip(types, counts):
        gm = nx.algorithms.isomorphism.GraphMatcher(h, h, node_match=operator.eq)
        result *= factorial(t) * sum(1 for _ in gm.isomorphisms_iter())**t
    return result

def eligible_matchings(rows):
    n = len(rows)
    full = (1 << n) - 1
    elig = [0] * n
    for size in (0, 1, 2):
        for S in combinations(range(n), size):
            alive = full ^ sum(1 << v for v in S)
            todo = alive
            while todo:
                c = flood(rows, (todo & -todo).bit_length()-1, todo)
                for u in bits(c):
                    elig[u] |= alive ^ c
                todo ^= c
    assert all(not (r & e) for r, e in zip(rows, elig))
    @lru_cache(None)
    def pm(mask):
        if not mask:
            return 1
        b = mask & -mask
        rest = mask ^ b
        return sum(pm(rest ^ (1 << v)) for v in bits(elig[b.bit_length()-1] & rest))
    return pm(full)

for n in (10, 12):
    reps = cubic_reps(n)
    mass = sum(factorial(n) // aut_order(g) for _, g in reps)
    assert mass == labeled_count(0, 0, n), (n, mass, labeled_count(0, 0, n))
    summary = Counter()
    inventory = []
    for rows, g in reps:
        c = nx.number_connected_components(g)
        summary[c, "cores"] += 1
        p = eligible_matchings(rows)
        if p:
            summary[c, "with_PM"] += 1
            summary[c, "PMs"] += p
            code = nx.to_graph6_bytes(g, header=False).strip().hex()
            inventory.append((c, code, p))
    print("ORDER", n, "unlabeled cores", len(reps), "verified labeled mass", mass)
    print("By component count:", sorted(summary.items()))
    print("Eligible cores (components, graph6 hex, eligible perfect matchings):")
    for row in sorted(inventory):
        print(*row)
```
