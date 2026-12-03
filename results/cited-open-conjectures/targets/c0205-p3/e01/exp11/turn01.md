```python
from itertools import combinations

def reachable(adj, start, deleted):
    seen = {start}
    stack = [start]
    while stack:
        u = stack.pop()
        for v in adj[u]:
            if v not in deleted and v not in seen:
                seen.add(v)
                stack.append(v)
    return seen

def check(family, k, n):
    if family == "cycle":
        V = set(range(n))
        arcs = {(u, (u + j) % n) for u in V for j in range(1, k + 1)}
        expected_joint = V
    else:
        A, B = set(range(k)), set(range(k, k + n))
        V = A | B
        arcs = {(u, v) for u in A for v in B} | {(v, u) for u in A for v in B}
        expected_joint = V if n == k else B

    out = [set() for _ in V]
    inc = [set() for _ in V]
    for u, v in arcs:
        assert u != v
        out[u].add(v)
        inc[v].add(u)
    joint = {v for v in V if len(out[v]) == len(inc[v]) == k}
    assert joint == expected_joint, (family, k, n, joint)
    assert len(V) >= k + 1

    strong_checks = 0
    for size in range(k):
        for deleted in combinations(sorted(V), size):
            S = set(deleted)
            live = V - S
            root = min(live)
            assert reachable(out, root, S) == reachable(inc, root, S) == live, (
                family, k, n, S
            )
            strong_checks += 1

    critical = 0
    for u, v in sorted(arcs):
        if family == "cycle":
            S = out[u] - {v}
        else:
            S = A - {u, v}
        assert len(S) == k - 1 and S.isdisjoint({u, v})
        out[u].remove(v)
        assert v not in reachable(out, u, S), (family, k, n, u, v, S)
        out[u].add(v)
        critical += 1
    return strong_checks, critical, len(joint)

print("family k n_range graphs vertex_deletion_checks certified_arcs joint_counts_in_n_order")
for k in range(2, 7):
    for family, ns in [("cycle", range(k + 1, 2*k + 4)),
                       ("bipartite", range(k, k + 5))]:
        rows = [check(family, k, n) for n in ns]
        print(family, k, (ns[0], ns[-1]), len(rows),
              sum(r[0] for r in rows), sum(r[1] for r in rows),
              [r[2] for r in rows])
```
