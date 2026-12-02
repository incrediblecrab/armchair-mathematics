```python
from collections import Counter
from itertools import combinations, product

def tree(m, j, h):
    parent = [-1, 0, 0]
    def path(v, length):
        for _ in range(length):
            parent.append(v)
            v = len(parent) - 1
        return v
    for A, stem in ((6*m, j), (6*m-2, h)):
        f = path(0, stem)
        path(f, 3)
        path(f, A-stem-3)
    return parent

def cut_type(parent, cuts):
    size = [1] * len(parent)
    closed = []
    for v in reversed(range(1, len(parent))):
        if v in cuts:
            closed.append(size[v])
        else:
            size[parent[v]] += size[v]
    return tuple(sorted(closed + [size[0]]))

def witness(parent, p):
    # A retained edge-cut mask certifies each reachable state.
    limit = Counter(p)
    dp = [{(1, ()): 0} for _ in parent]
    for v in reversed(range(1, len(parent))):
        u = parent[v]
        new = {}
        for (a, s), x in dp[u].items():
            for (b, t), y in dp[v].items():
                closed = tuple(sorted(s+t))
                if not Counter(closed) <= limit:
                    continue
                if a+b <= max(p):
                    new.setdefault((a+b, closed), x | y)
                if closed.count(b) < limit[b]:
                    new.setdefault((a, tuple(sorted(closed+(b,)))),
                                   x | y | (1 << v))
        dp[u] = new
    return next((mask for (a, s), mask in dp[0].items()
                 if tuple(sorted((a,)+s)) == p), None)

def marked_groups(parent, A):
    n = len(parent)
    adj = [[] for _ in parent]
    for v in range(1, n):
        adj[v].append(parent[v])
        adj[parent[v]].append(v)
    terms = []
    for r in range(n):
        order, pred = [r], {r: -1}
        for v in order:
            for w in adj[v]:
                if w != pred[v]:
                    pred[w] = v
                    order.append(w)
        size = [1] * n
        for v in reversed(order[1:]):
            size[pred[v]] += size[v]
        m = sum(size[v] % 2 == 0 for v in order[1:])
        isolate = all(size[w] % 2 == 0 for w in adj[r])
        terms.append((-1)**((n-3)//2+m) * (1-(2**len(adj[r]))*isolate))
    return sum(terms[:3]), sum(terms[3:3+A]), sum(terms[3+A:])

# For these triples the 3-edge tines cannot be cut. Try their
# predicted weighted-path obstructions first, then verify by tree DP.
predicted = {
    (2,3,5): (7,9,9),   (2,7,1): (4,4,17),
    (3,3,5): (9,10,18), (3,3,7): (7,7,23),
    (3,5,7): (11,13,13), (3,7,1): (9,9,19),
}

for m in (2, 3):
    n = 12*m+1
    counts = Counter()
    for j, h in product((1,3,5,7), repeat=2):
        if min(6*m-j-3, 6*m-2-h-3) < 2:
            continue
        parent = tree(m, j, h)
        groups = marked_groups(parent, 6*m)
        edges = range(1, n)  # v denotes the edge (parent[v],v)
        splits = {cut_type(parent, (v,))[0] for v in edges}
        missing = sorted(set(range(1, n//2+1)) - splits)
        print((m,j,h), "coefficient", sum(groups), end="; ")
        if missing:
            counts["two-part rejection"] += 1
            print("missing smaller sides", missing)
            continue
        p = predicted[m,j,h]
        mask = witness(parent, p)
        b = sum(cut_type(parent, cuts) == p for cuts in combinations(edges, 2))
        assert mask is None and b == 0
        counts["three-part rejection"] += 1
        print("all splits present; target", p, "root witness", mask,
              "exact two-cut count", b, "marked groups", groups)
    print("m =", m, dict(counts), flush=True)
```
