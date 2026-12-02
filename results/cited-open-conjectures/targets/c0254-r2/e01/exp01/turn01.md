```python
from collections import Counter, defaultdict
from functools import cache
from itertools import combinations, combinations_with_replacement
import networkx as nx

def cubic_orders(n):
    # Number vertices in discovery order. When processing i, its fresh
    # neighbors can always receive the next consecutive labels.
    adj = [0] * n
    def visit(i, seen):
        if i == n:
            g = nx.Graph()
            g.add_nodes_from(range(n))
            g.add_edges_from((u, v) for u in range(n) for v in range(u)
                             if adj[u] & (1 << v))
            yield g
            return
        if i == seen:
            return
        need = 3 - adj[i].bit_count()
        old = [v for v in range(i + 1, seen) if adj[v].bit_count() < 3]
        for fresh in range(max(0, need - len(old)), min(need, n - seen) + 1):
            for chosen in combinations(old, need - fresh):
                ends = chosen + tuple(range(seen, seen + fresh))
                for v in ends:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i
                yield from visit(i + 1, seen + fresh)
                for v in ends:
                    adj[i] ^= 1 << v
                    adj[v] ^= 1 << i

    buckets = defaultdict(list)
    for g in visit(0, 1):
        key = tuple(sorted((nx.triangles(g, v), tuple(sorted(dist.values())))
                           for v, dist in nx.all_pairs_shortest_path_length(g)))
        if not any(nx.is_isomorphic(g, h) for h in buckets[key]):
            buckets[key].append(g)
            yield g

def edge_reps(g):
    autos = list(nx.isomorphism.GraphMatcher(g, g).isomorphisms_iter())
    left = {tuple(sorted(e)) for e in g.edges()}
    while left:
        u, v = min(left)
        orbit = {tuple(sorted((a[u], a[v]))) for a in autos}
        assert orbit <= left
        left -= orbit
        yield u, v

def leaf_table(g, u, v):
    n = len(g)
    h = g.copy()
    h.remove_edge(u, v)
    h.add_edges_from(((u, n), (v, n)))
    adj = [sum(1 << j for j in h[i]) for i in range(n + 1)]
    out = [set(), set()]
    for old in range(1 << n):
        black = old | (1 << n)
        if all((a & (black if black & (1 << i) else ~black)).bit_count() <= 1
               for i, a in enumerate(adj)):
            load = (adj[n] & black).bit_count()
            out[load].add(2 * black.bit_count() - (n + 1))
    # White-port rows are the negatives of the corresponding black rows.
    return tuple(map(frozenset, out))

def keep(pool, table, witness):
    if table not in pool or witness < pool[table]:
        pool[table] = witness

def show(t):
    return tuple(sorted(row) for row in t)

pool = {}
base_freq = Counter()
for n, expected in [(4, 1), (6, 2), (8, 5), (10, 19)]:
    graphs = list(cubic_orders(n))
    assert len(graphs) == expected, (n, len(graphs))
    bridgeless = orbits = 0
    for g in graphs:
        if nx.has_bridges(g):
            continue
        bridgeless += 1
        g6 = nx.to_graph6_bytes(g, header=False).decode().strip()
        for u, v in edge_reps(g):
            orbits += 1
            t = leaf_table(g, u, v)
            base_freq[t] += 1
            keep(pool, t, (n + 1, f"{g6}/{u}-{v}"))
    print("order, connected, bridgeless, edge orbits:", n, len(graphs), bridgeless, orbits)

for t in sorted(pool, key=show):
    print("base black-port rows [load 0, load 1], orbit count, witness:",
          show(t), base_freq[t], pool[t])

@cache
def sums(a, b):
    return frozenset(x + y for x in a for y in b)

@cache
def white(child):
    return frozenset(-d for d in child[0] | child[1])

def attach(parent, child):
    # Parent black. A white child adds no load; a black child requires
    # both the parent and child to have zero load before attachment.
    p0, p1 = parent
    w = white(child)
    return sums(p0, w), sums(p1, w) | sums(p0, child[0])

single = (frozenset({1}), frozenset())

for depth in range(3):
    tables = sorted(pool, key=show)
    pairs = {(a, b): attach(attach(single, a), b)
             for a, b in combinations_with_replacement(tables, 2)}
    hist = Counter()
    best = {}
    for i, a in enumerate(tables):
        for j in range(i, len(tables)):
            b = tables[j]
            ab = pairs[a, b]
            for c in tables[j:]:
                r0, r1 = attach(ab, c)
                black_hub = r0 | r1
                assert black_hub
                m = min(map(abs, black_hub))
                hist[m] += 1
                if m:
                    branches = tuple(pool[t] for t in (a, b, c))
                    order = 1 + sum(n for n, _ in branches)
                    spectrum = sorted(black_hub | {-d for d in black_hub})
                    record = (order, branches, tuple(spectrum), tuple(map(show, (a, b, c))))
                    keys = [("minimum |D|", m)]
                    if len({n for n, _ in branches}) == 3:
                        keys.append(("three unequal orders, minimum |D|", m))
                    for key in keys:
                        if key not in best or record < best[key]:
                            best[key] = record
    print("depth, cumulative full tables, unordered hub triples, histogram of minimum |D|:",
          depth, len(tables), sum(hist.values()), sorted(hist.items()))
    for key, record in best.items():
        print(key, "smallest representative:", record)
    print("tables with neither M nor F:",
          sum(1 not in (a | b) and -1 not in a for a, b in tables))
    if depth < 2:
        nxt = pool.copy()
        for (a, b), t in pairs.items():
            na, xa = pool[a]
            nb, xb = pool[b]
            keep(nxt, t, (1 + na + nb, f"({xa},{xb})"))
        pool = nxt
```
