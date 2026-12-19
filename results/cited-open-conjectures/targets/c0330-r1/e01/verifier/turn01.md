```python
from itertools import combinations, permutations
from math import comb

def verify(vertices, host_edges, target_edges):
    bit = {e: 1 << i for i, e in enumerate(combinations(vertices, 2))}

    def encode(edges):
        return sum(bit[tuple(sorted(e))] for e in edges)

    # Host and target have the same vertex set, so every injection is a permutation.
    images = set()
    for perm in permutations(vertices):
        f = dict(zip(vertices, perm))
        images.add(encode((f[u], f[v]) for u, v in target_edges))

    graphs = range(1 << len(bit))
    contains = [any((g & h) == h for h in images) for g in graphs]
    saturated = [
        g for g in graphs
        if not contains[g] and all(contains[g | b] for b in bit.values() if g & b)
    ]
    witness = encode(host_edges)
    assert witness in saturated
    minimum = min(g.bit_count() for g in saturated)
    print(dict(vertices=vertices, host_edges=sorted(host_edges),
               target_edges=len(target_edges), contains_target=contains[witness],
               quantified_edges=witness.bit_count(), graphs_checked=len(graphs),
               saturated_graphs=len(saturated), minimum=minimum))
    return minimum

k, s, n = 3, 3, 6
a_k = k  # First branch of (1.1).
assert k >= 3 and s >= 3 and n >= a_k + s

center = tuple(range(1, s + 1))
path = tuple(range(s + 1, s + k + 1))
join_edges = (set(combinations(center, 2)) | set(zip(path, path[1:]))
              | {(u, v) for u in center for v in path})
lhs = verify(tuple(range(1, n + 1)), set(), join_edges)

p = tuple(range(1, k + 1))
path_min = verify(tuple(range(1, n - s + 1)), set(), set(zip(p, p[1:])))
rhs = comb(s, 2) + s * (n - s) + path_min
print(dict(order_bound=a_k + s, lhs=lhs, rhs=rhs, refutes=(lhs != rhs)))
```
