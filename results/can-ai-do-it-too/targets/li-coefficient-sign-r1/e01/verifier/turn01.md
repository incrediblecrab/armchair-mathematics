```python
from collections import Counter
from math import prod

T23 = [(i, i + 1) for i in range(1, 20)] + [(9, 21), (9, 22), (10, 23)]
T31 = []
fresh = 2
for length in (1, 2, 12, 15):
    v = 1
    for _ in range(length):
        T31.append((v, fresh))
        v, fresh = fresh, fresh + 1

def partitions(n, least=1):
    if n == 0:
        yield ()
    for i in range(least, n + 1):
        for rest in partitions(n - i, i):
            yield (i,) + rest

def add(table, key, count, mask):
    if key in table:
        old_count, old_mask = table[key]
        table[key] = (old_count + count, min(mask, old_mask))
    else:
        table[key] = (count, mask)

def cut_types(n, edges):
    adj = {v: [] for v in range(1, n + 1)}
    for j, (u, v) in enumerate(edges):
        adj[u].append((v, j))
        adj[v].append((u, j))
    seen = set()

    def visit(v, parent):
        assert v not in seen
        seen.add(v)
        # Key: size of the component containing v, sorted other sizes.
        states = {(1, ()): (1, 0)}
        for w, j in adj[v]:
            if w == parent:
                continue
            child = visit(w, v)
            nxt = {}
            for (a, xs), (ca, ma) in states.items():
                for (b, ys), (cb, mb) in child.items():
                    count, mask = ca * cb, ma | mb
                    closed = xs + ys
                    add(nxt, (a + b, tuple(sorted(closed))), count, mask)
                    add(nxt, (a, tuple(sorted(closed + (b,)))), count, mask | (1 << j))
            states = nxt
        return states

    types = {}
    for (a, xs), (count, mask) in visit(1, None).items():
        add(types, tuple(sorted(xs + (a,))), count, mask)
    assert len(seen) == n and len(edges) == n - 1
    assert sum(c for c, m in types.values()) == 1 << (n - 1)

    # Independently reconstruct components of each witness from its uncut edges.
    for expected, (_, mask) in types.items():
        parent = list(range(n + 1))
        def find(v):
            while parent[v] != v:
                v = parent[v]
            return v
        for j, (u, v) in enumerate(edges):
            if not (mask >> j) & 1:
                parent[find(u)] = find(v)
        sizes = Counter(find(v) for v in adj)
        assert tuple(sorted(sizes.values())) == expected

    all_types = set(partitions(n))
    missing = sorted(all_types - types.keys())
    hubs = {v: [w for w, j in adj[v] if len(adj[w]) == 1]
            for v in adj if len(adj[v]) == 4}
    print("n, max degree, degree-4 vertices and their leaf neighbors:",
          n, max(map(len, adj.values())), hubs)
    print("witnessed types, integer partitions, missing count, first missing:",
          len(types), len(all_types), len(missing), missing[:1])
    return types

B = cut_types(23, T23)
cut_types(31, T31)

# From the coloring definition, inclusion-exclusion on monochromatic edges
# gives sign (-1)^(23-len(mu)) and a factor p_d for each component of size d.
# Set e2=1, e3=z, z^2=0, and all other positive-degree e_i=0. By homogeneity
# the linear coefficient in z is precisely [e3 e2^10]. Compute p_d as pairs
# (constant, linear) via sum p_d t^d = -t D'(t)/D(t), D=1+t^2-z t^3.
p = [(0, 0)] * 24
for d in range(1, 24):
    a, b = p[d - 2] if d >= 2 else (0, 0)
    c = p[d - 3][0] if d >= 3 else 0
    p[d] = (-2 * (d == 2) - a, 3 * (d == 3) - b + c)

coef = 0
A = [0] * 11
for mu, (count, _) in B.items():
    a, b = 1, 0
    for d in mu:
        c, f = p[d]
        a, b = a * c, a * f + b * c
    coef += (-1)**(23 - len(mu)) * count * b
    odd = [d for d in mu if d % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[len(mu) - 1] += count * odd[0]

weighted = sum(x * (-2)**q for q, x in enumerate(A))
assert weighted == coef
print("odd-size-weighted cut counts:", A)
print("elementary coefficient, by inclusion-exclusion and by weighted cuts:", coef, weighted)
```
