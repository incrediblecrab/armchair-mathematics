```python
from collections import Counter
from itertools import combinations, permutations

examples = {
    4: (38, 21, 67, 176, 552, 1048, 15, 2369, 2242, 1412, 2584, 1824),
    5: (42, 73, 304, 131, 548, 2068, 149, 90, 3585, 3108, 450, 1800),
}
V = range(12)
ALL = (1 << 12) - 1
deletions = [(s, ALL ^ sum(1 << v for v in s))
             for k in range(3) for s in combinations(V, k)]

def union_table(adj):
    table = [0] * (1 << 12)
    for s in range(1, len(table)):
        bit = s & -s
        table[s] = table[s ^ bit] | adj[bit.bit_length() - 1]
    return table

def closure(table, root, live):
    r = 1 << root
    while True:
        t = r | (table[r] & live)
        if r == t:
            return r
        r = t

def reverse(adj):
    return [sum(1 << u for u in V if adj[u] >> v & 1) for v in V]

for f, adj in examples.items():
    arcs = [(u, v) for u in V for v in V if adj[u] >> v & 1]
    H = [(u, v) for u, v in arcs if u >= 6 > v]
    F = [(u, v) for u, v in arcs if u < 6 <= v]
    deg = [(reverse(adj)[v].bit_count(), adj[v].bit_count()) for v in V]
    assert deg == [(4, 3)] * 6 + [(3, 4)] * 6
    assert len(arcs) == 42 and all(u != v for u, v in arcs)
    assert len(F) == f and len(H) == f + 6
    comp = list(V)
    for u, v in H:
        a, b = comp[u], comp[v]
        assert a != b
        comp = [a if c == b else c for c in comp]
    assert len(set(comp)) == 6 - f
    matchings = [tuple((6+i, j) for i, j in enumerate(p))
                 for p in permutations(range(6))
                 if all((6+i, j) in H for i, j in enumerate(p))]
    M, = matchings

    # Test the definitions directly, including both directions of reachability.
    failures = {}
    for e in [None] + arcs:
        rows = list(adj)
        if e is not None:
            u, v = e
            rows[u] ^= 1 << v
        fw, bw = union_table(rows), union_table(reverse(rows))
        witnesses = []
        for s, live in deletions:
            root = (live & -live).bit_length() - 1
            r, t = closure(fw, root, live), closure(bw, root, live)
            if r != live or t != live:
                assert e is not None and u not in s and v not in s
                reached = closure(fw, u, live)
                assert not (reached >> v & 1)
                witnesses.append((s, reached))
        failures[e] = witnesses
    assert not failures[None]
    assert all(failures[e] for e in arcs if e not in H)

    core = list(adj)
    for u, v in M:
        core[u] ^= 1 << v
    assert all(x.bit_count() == 3 for x in core + reverse(core))
    neighbors = union_table(core)
    hist = Counter()
    singletons = {e: set() for e in M}
    disconnected = []
    for s, live in deletions:
        nrecords = 0
        left = (live - 1) & live
        while left:
            right = live ^ left
            if not (neighbors[left] & right):
                exits = [e for e in M if left >> e[0] & 1 and right >> e[1] & 1]
                hist[len(exits)] += 1
                assert exits
                if len(exits) == 1:
                    singletons[exits[0]].add(s)
                nrecords += 1
            left = (left - 1) & live
        if nrecords:
            disconnected.append(s)
    for e in M:
        assert singletons[e] == {s for s, reached in failures[e]}
    print("pair", (f, len(H)), "unique M", M,
          "D strong deletions", len(deletions), "critical arcs",
          sum(bool(failures[e]) for e in arcs))
    print("C disconnected deletions", len(disconnected),
          "exit-record histogram (size:count)", dict(sorted(hist.items())))
    print("critical H (arc, first separator, reachable mask, number of separators)",
          [(e, *failures[e][0], len(failures[e])) for e in H if failures[e]])
    print("removable H (strong after all 79 deletions)", [e for e in H if not failures[e]])
```
