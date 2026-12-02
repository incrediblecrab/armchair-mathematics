```python
from collections import Counter

def certify(lengths, sample):
    # Hub 0; label each leg consecutively from the hub outward.
    parent = [-1]
    for k in lengths:
        u = 0
        for _ in range(k):
            parent.append(u)
            u = len(parent) - 1
    n = len(parent)

    # State: (size of component containing subtree root, other component sizes).
    # Its witness is an edge-cut mask: bit v cuts {v, parent[v]}.
    states = [{(1, ()): 0} for _ in parent]
    for v in range(n - 1, 0, -1):
        u = parent[v]
        new = {}
        for (i, a), s in states[u].items():
            for (j, b), t in states[v].items():
                q = tuple(sorted(a + b))
                new.setdefault((i + j, q), s | t)
                new.setdefault((i, tuple(sorted(q + (j,)))), s | t | (1 << v))
        states[u] = new
        states[v] = None

    cert = {}
    for (i, q), mask in states[0].items():
        cert.setdefault(tuple(sorted(q + (i,))), mask)

    # Decode and check one actual connected partition per distinct type.
    for typ, mask in cert.items():
        root = [0] * n
        for v in range(1, n):
            root[v] = v if (mask >> v) & 1 else root[parent[v]]
        assert tuple(sorted(Counter(root).values())) == typ

    p = [1] + [0] * n
    for k in range(1, n + 1):
        for s in range(k, n + 1):
            p[s] += p[s - k]
    assert len(cert) == p[n]
    print("legs", lengths, "verified types", len(cert), "p(n)", p[n],
          "singleton-free", sum(t[0] >= 2 for t in cert))
    print("sample", sample, "cut edges",
          [(parent[v], v) for v in range(1, n) if (cert[sample] >> v) & 1])

certify((1, 2, 12, 15), (4,) * 4 + (5,) * 3)
certify((1, 2, 12, 16), (2,) * 16)
certify((1, 2, 12, 21), (4,) * 8 + (5,))
```
