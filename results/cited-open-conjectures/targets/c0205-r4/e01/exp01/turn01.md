```python
from collections import Counter, defaultdict
from itertools import combinations, product

def reach(rows, root, keep):
    seen = todo = 1 << root
    while todo:
        bit = todo & -todo
        todo ^= bit
        new = rows[bit.bit_length() - 1] & keep & ~seen
        seen |= new
        todo |= new
    return seen

def rooted_tree(rows, root, keep, reverse=False):
    seen = {root}
    queue = [root]
    edges = []
    for u in queue:
        for v in range(len(rows)):
            if v not in seen and rows[u] & keep & (1 << v):
                seen.add(v)
                queue.append(v)
                edges.append((v, u) if reverse else (u, v))
    assert len(edges) == keep.bit_count() - 1
    return edges

def search(k):
    m = k + 1
    n = 2 * m
    full = (1 << n) - 1
    P, Q = range(m), range(m, n)
    trees = defaultdict(list)

    # A connected undirected graph on n vertices with n-1 edges is a tree.
    for T in combinations(product(Q, P), n - 1):
        und = [0] * n
        for x, y in T:
            und[x] |= 1 << y
            und[y] |= 1 << x
        if reach(und, 0, full) == full:
            degrees = tuple(row.bit_count() for row in und)
            trees[degrees].append(T)
    tree_count = sum(map(len, trees.values()))
    assert tree_count == m ** (2 * k)

    deletions = []
    for size in range(k):
        for S in combinations(range(n), size):
            keep = full ^ sum(1 << v for v in S)
            root = (keep & -keep).bit_length() - 1
            deletions.append((S, keep, root))

    light = {(i, m + i) for i in range(k)}
    internal = {(x, y) for side in (P, Q) for x in side for y in side if x != y}
    omissions = list(product(*[tuple(j for j in P if j != i) for i in range(k)]))
    candidates = strong = 0
    dispensable_hist = Counter()

    for a, b in product(omissions, repeat=2):
        missing = {(i, a[i]) for i in range(k)} | {(m + b[i], m + i) for i in range(k)}
        base = tuple(sorted(light | (internal - missing)))
        key = tuple(1 + f.count(i) for f in (a, b) for i in P)

        for T in trees[key]:
            candidates += 1
            arcs = base + T
            out, inc = [0] * n, [0] * n
            for x, y in arcs:
                out[x] |= 1 << y
                inc[y] |= 1 << x
            degree_pairs = [(inc[v].bit_count(), out[v].bit_count()) for v in range(n)]
            assert degree_pairs == [(m, k)] * m + [(k, m)] * m

            if any(reach(out, r, keep) != keep or reach(inc, r, keep) != keep
                   for _, keep, r in deletions):
                continue
            strong += 1

            def separator(x, y):
                endpoints = (1 << x) | (1 << y)
                out[x] ^= 1 << y
                try:
                    for S, keep, _ in deletions:
                        if keep & endpoints == endpoints and not (reach(out, x, keep) & (1 << y)):
                            return S
                    return None
                finally:
                    out[x] ^= 1 << y

            # Every base arc has a tail of outdegree k or a head of indegree k.
            witnesses = {(x, y): separator(x, y) for x, y in T}
            dispensable = sum(S is None for S in witnesses.values())
            dispensable_hist[dispensable] += 1
            if dispensable == 0:
                for x, y in base:
                    witnesses[x, y] = separator(x, y)
                assert all(S is not None for S in witnesses.values())
                print("HIT k,n =", k, n, "arcs =", sorted(arcs),
                      "degrees (in,out) in vertex order =", degree_pairs)
                for S, keep, r in deletions:
                    print("S =", S, "root =", r,
                          "in-tree =", rooted_tree(inc, r, keep, reverse=True),
                          "out-tree =", rooted_tree(out, r, keep))
                print("arc -> deleted vertices blocking tail-to-head reachability:",
                      sorted(witnesses.items()))

    assert candidates == {2: 49, 3: 12544}[k]
    assert sum(dispensable_hist.values()) == strong
    print("k,n =", (k, n), "heavy trees =", tree_count,
          "fixed-matching candidates =", candidates, "strongly k-connected =", strong,
          "histogram {number of dispensable arcs: strong candidates} =", dict(sorted(dispensable_hist.items())),
          "minimal hits =", dispensable_hist[0], flush=True)

for k in (2, 3):
    search(k)
```
