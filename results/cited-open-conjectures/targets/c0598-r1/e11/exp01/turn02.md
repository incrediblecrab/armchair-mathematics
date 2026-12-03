```python
from itertools import permutations

def extend(G, mask):
    n = len(G)
    neighbors = frozenset(i for i in range(n) if mask >> i & 1)
    return tuple(s | {n} if i in neighbors else s for i, s in enumerate(G)) + (neighbors,)

def induced_p8(G):
    def grow(p):
        if len(p) == 8:
            return p
        for w in sorted(G[p[-1]]):
            if w not in p and all(w not in G[v] for v in p[:-1]):
                q = grow(p + (w,))
                if q is not None:
                    return q
    for v in reversed(range(len(G))):
        q = grow((v,))
        if q is not None:
            return q

edges = ([(i, i+1) for i in range(6)] +
         [(i, 7+i) for i in range(5)] + [(6, 7+i) for i in range(5)] +
         [(7, 8), (7, 10)])
G = [set() for _ in range(12)]
for a, b in edges:
    G[a].add(b)
    G[b].add(a)
G = tuple(map(frozenset, G))
K = tuple(range(5))
states = {(K, 6)} | {(tuple(v for v in range(6) if v != i), 7+i) for i in K}
D0 = (0, 1, 2, 4, 5)
D1 = (0, 1, 3, 4, 5)
D2 = (0, 1, 5, 6, 12)
D3 = (1, 2, 3, 4, 8)
C11 = (0, 1, 2, 3, 5)
tree = {
    (): (C11, 11, D0, [2120]),
    (2120,): (D0, 12, D1, [4096]),
    (2120, 4096): (D1, 13, D2, [12176]),
    (2120, 4096, 12176): (K, 6, D3, [16449, 24289]),
    (2120, 4096, 12176, 16449): (C11, 11, D1, []),
    (2120, 4096, 12176, 24289): (C11, 11, (2, 3, 4, 5, 15), []),
}
visited = set()
total = 0

def replay(G, states, history):
    global total
    n = len(G)
    visited.add(history)
    assert induced_p8(G) is None
    C, r, D, expected = tree[history]
    assert (C, r) in states
    assert all(v != s and s not in G[v] for cops, s in states for v in cops)
    matching = next(ds for ds in permutations(D)
                    if all(c == d or d in G[c] for c, d in zip(C, ds)))
    guarded = set(D).union(*(G[d] for d in D))
    assert not (G[r] | {r}) - guarded
    good, certificates = [], {}
    tested = 0
    for m in range(1 << n):
        if not (m >> r & 1) or any(m >> d & 1 for d in D):
            continue
        tested += 1
        H = extend(G, m)
        p = induced_p8(H)
        if p is None:
            good.append(m)
        else:
            assert n in p and len(set(p)) == 8
            assert all((p[j] in H[p[i]]) == (j == i+1)
                       for i in range(8) for j in range(i+1, 8))
            # The same path certifies every mask agreeing on its seven old vertices.
            support = sum(1 << v for v in p if v != n)
            certificates.setdefault((support, m & support), p)
    assert good == expected, (history, good)
    total += tested
    print("history", history, "matching", tuple(zip(C, matching)),
          "safe named 0; tested", tested, "surviving fresh masks", good)
    if not good:
        left = {m for m in range(1 << n)
                if m >> r & 1 and not any(m >> d & 1 for d in D)}
        witnesses = []
        while left:
            key = max(certificates, key=lambda sv: sum((m & sv[0]) == sv[1] for m in left))
            witnesses.append(certificates[key])
            left = {m for m in left if (m & key[0]) != key[1]}
        print("terminal P8 witness cover (fresh vertex = 16):", witnesses)
    for m in good:
        replay(extend(G, m), states | {(D, n)}, history + (m,))

replay(G, states, ())
assert visited == set(tree)
print("independent replay complete:", len(visited), "nodes;", total, "safety-compatible masks tested")
```
