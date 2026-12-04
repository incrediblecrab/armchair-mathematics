```python
from collections import Counter, deque
from itertools import combinations_with_replacement as cwr

def replace(t, i, v):
    return tuple(sorted(t[:i] + (v,) + t[i+1:]))

def weight_moves(t, k):
    for i, w in enumerate(t):
        if w < k:
            yield replace(t, i, w + 1), k - w
        if w:
            yield replace(t, i, w - 1), w

def packet_moves(p):
    for i, t in enumerate(p):
        for u, m in weight_moves(t, 2):
            yield replace(p, i, u), m

def graph(vertices, moves, degree):
    g = {}
    for x in vertices:
        c = Counter()
        for y, m in moves(x):
            c[y] += m
        assert sum(c.values()) == degree
        g[x] = c
    assert all(g[y][x] > 0 for x in g for y in g[x])
    return g

def components(g, cutoff):
    ids, sizes = {}, []
    for root in g:
        if root in ids:
            continue
        i = len(sizes)
        q = deque([root])
        ids[root] = i
        size = 0
        while q:
            x = q.popleft()
            size += 1
            for y, m in g[x].items():
                if y not in ids and max(m, g[y][x]) > cutoff:
                    ids[y] = i
                    q.append(y)
        sizes.append(size)
    return ids, sizes

packets = list(cwr(range(3), 4))
g = graph(cwr(packets, 3), packet_moves, 24)
p0 = ((0,0,0,0),) * 3
p1 = replace(p0, 0, (0,0,0,2))
ids, sizes = components(g, 4)
assert ids[p0] == ids[p1]

# Bit moves affect one factor only, so the equality components of
# either full quotient are Cartesian products of factor components.
for split in [(5,), (2,3)]:
    vertices, comps, origin_size = len(g), len(sizes), sizes[ids[p0]]
    for n in split:
        t = graph(cwr(range(4), n), lambda x: weight_moves(x, 3), 3*n)
        ti, ts = components(t, 4)
        vertices *= len(t)
        comps *= len(ts)
        origin_size *= ts[ti[(0,)*n]]
    print(split, "vertices", vertices, "components", comps,
          "origin component size", origin_size, "opposite pins identified")

# Shortest pin contradiction at the strongest cutoff for this pair-only path test.
for k in range(24, 3, -1):
    ids, _ = components(g, k)
    if ids[p0] == ids[p1]:
        break
prev = {p0: None}
q = deque([p0])
while p1 not in prev:
    x = q.popleft()
    for y, m in g[x].items():
        if y not in prev and max(m, g[y][x]) > k:
            prev[y] = x
            q.append(y)
path = [p1]
while path[-1] != p0:
    path.append(prev[path[-1]])
path.reverse()
print("strongest contradictory cutoff", k, "shortest path length", len(path)-1)
for i, p in enumerate(path):
    print("/".join("".join(map(str, t)) for t in p),
          "" if not i else (g[path[i-1]][p], g[p][path[i-1]]))
```
