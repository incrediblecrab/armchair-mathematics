```python
from itertools import combinations, combinations_with_replacement, permutations, product

def adjacency(n, edges):
    g = [0] * n
    for u, v in edges:
        g[u] |= 1 << v
        g[v] |= 1 << u
    return tuple(g)

def add(g, mask):
    n = len(g)
    return tuple(row | (((mask >> i) & 1) << n) for i, row in enumerate(g)) + (mask,)

def signature(g, vertices):
    return sum(((g[u] >> v) & 1) << j
               for j, (u, v) in enumerate(combinations(vertices, 2)))

def path_signatures(k):
    path = adjacency(k, zip(range(k - 1), range(1, k)))
    return {signature(path, p) for p in permutations(range(k))}

P5 = path_signatures(5)

def has_p5_using(g, required):
    other = [v for v in range(len(g)) if v not in required]
    return any(signature(g, s + required) in P5
               for s in combinations(other, 5 - len(required)))

def safety(g, k, masks, replies):
    n = len(g)
    positions = list(combinations_with_replacement(range(n), k))
    index = {p: i for i, p in enumerate(positions)}
    walk = [[v for v in range(n) if (g[u] | (1 << u)) & (1 << v)]
            for u in range(n)]
    moves = [sorted({index[tuple(sorted(q))] for q in product(*(walk[u] for u in p))})
             for p in positions]
    D = [sum(1 << j for j, mask in enumerate(masks)
             if all(not (mask & (1 << u)) for u in p)) for p in positions]
    history = []
    while True:
        history.append((sum(x.bit_count() for x in D), sum(bool(x) for x in D)))
        pred = [sum(1 << j for j, nbr in enumerate(replies) if nbr & x) for x in D]
        E = D.copy()
        for i, targets in enumerate(moves):
            for q in targets:
                E[i] &= pred[q]
        if E == D:
            return positions, D, history
        D = E

# Named order: a,b,c,x,y,z.
g = adjacency(6, [(0,1),(1,2),(0,3),(1,4),(2,5),(3,4),(4,5),(3,5)])
assert not has_p5_using(g, ())
closed = [r | (1 << i) for i, r in enumerate(g)]
masks = [m for m in range(64) if m & 7 and not has_p5_using(add(g,m), (6,))]
assert set(closed) <= set(masks)
replies = [0] * len(masks)
for i, m in enumerate(masks):
    h = add(g, m)
    for j in range(i, len(masks)):
        t = add(h, masks[j] | (1 << 6))
        if not has_p5_using(t, (6,7)):
            replies[i] |= 1 << j
            replies[j] |= 1 << i
assert all(row & (1 << i) for i, row in enumerate(replies))

pos, D, hist = safety(g, 2, masks, replies)
print("seed masks by low three bits:",
      {t: sum(m & 7 == t for m in masks) for t in range(1,8)})
print("compatible unordered distinct mask pairs:", sum(r.bit_count()-1 for r in replies)//2)
print("abstract rounds (safe states, nonempty openings):", hist)
print("fixed-point masks for opening a,c:",
      [m for i,m in enumerate(masks) if D[pos.index((0,2))] & (1 << i)])
print("winning named openings:", [p for p,x in zip(pos,D) if not x])

for k in (1,2):
    _, d, hist = safety(g, k, closed, closed)
    print("unrestricted seed game:", k, "cops; rounds:", hist, "winning openings:", d.count(0))
for k in (4,5,6):
    paths = path_signatures(k)
    print("induced P%d vertex sets on seed:" % k,
          sum(signature(g,s) in paths for s in combinations(range(6),k)))
```
