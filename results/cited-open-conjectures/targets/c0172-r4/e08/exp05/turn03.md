```python
from itertools import combinations, product
from collections import Counter

A = tuple(range(1, 6))
B = tuple(range(6, 11))
C = set(range(4))
cap = [(0, B[i-1], B[i]) for i in range(5)]
belt = [(A[i], B[i-1], B[i]) for i in range(5)]
rim = [(A[i], A[(i+1)%5], B[i]) for i in range(5)]

def adj(faces):
    n = 1 + max(max(f) for f in faces)
    g = [set() for _ in range(n)]
    for f in faces:
        for u, v in combinations(f, 2):
            g[u].add(v)
            g[v].add(u)
    return g

g0 = adj(cap + belt + rim)
interior, dynamic = [], []
for tail in product(range(4), repeat=8):
    c = (0,) + tail[:5] + (1, 2) + tail[5:]
    if not all(len({c[v] for v in f}) == 3 for f in cap+belt+rim):
        continue
    seen = [len({c[u] for u in ns}) for ns in g0]
    if all(seen[v] >= 3 for v in (0,)+B):
        interior.append(c)
        if min(seen) >= 3:
            dynamic.append(c)
assert len(interior) == 20 and len(dynamic) == 5
template = min(dynamic)
print("fixed all-length template:", ''.join(map(str, template)))
print("original open-neighborhood sizes in colors:",
      [len({template[u] for u in ns}) for ns in g0])

# For path a,x1,...,xt,b opposite h, every new vertex sees
# h and its two path neighbors. Choose all path colors != h.
# For t>0 additionally require x1 and xt each to supply a third
# color beyond the two B-neighbors at its respective old endpoint.
def fan(c, i):
    a, b = c[A[i]], c[A[(i+1)%5]]
    h, left, right = c[B[i]], c[B[i-1]], c[B[(i+1)%5]]
    S = C - {h}
    assert {a,b} <= S and a != b and left != h and right != h
    start = {(a,x) for x in S if x != left}
    def successors(pair):
        x,y = pair
        return [(y,z) for z in S if z != x]
    def terminal(pair):
        x,y = pair
        return x != b and y != right
    return start, successors, terminal

def orbit(c, i):
    state, succ, accept = fan(c, i)
    state = frozenset(state)
    visited = {}
    t = 1
    while state not in visited:
        visited[state] = t
        assert any(accept(p) for p in state), (c,i,t)
        state = frozenset(q for p in state for q in succ(p))
        t += 1
    return visited[state], t - visited[state], len(state)

orbits = Counter(orbit(c,i) for c in interior for i in range(5))
print("all 100 template/fan reachability orbits accept at every t>=1;",
      "(first periodic t, period, repeated-state size):", sorted(orbits.items()))
print("fixed template's five orbits:", [orbit(template,i) for i in range(5)])

def pathcount(c, i, t):
    if t == 0:
        return 1
    start,succ,accept = fan(c,i)
    ways = Counter({p:1 for p in start})
    for _ in range(1,t):
        out = Counter()
        for p,k in ways.items():
            for q in succ(p):
                out[q] += k
        ways = out
    return sum(k for p,k in ways.items() if accept(p))

from math import prod
L = (1,2,1,2,1)
constructive = 6 * sum(prod(pathcount(c,i,t) for i,t in enumerate(L))
                       for c in interior)
print("distinct pinned constructive witnesses common to all old-face masks at initial L:",
      constructive)

# Cross-check the interface argument against actual core neighborhoods,
# including mixtures of split and unsplit edges.
def pathwitness(c,i,t):
    if t == 0:
        return ()
    start,succ,accept = fan(c,i)
    paths = {p:(p[1],) for p in sorted(start)}
    for _ in range(1,t):
        paths = {q:path+(q[1],) for p,path in paths.items() for q in succ(p)}
    return next(path for p,path in paths.items() if accept(p))

for lengths in product(range(4), repeat=5):
    faces = cap+belt
    colors = list(template)
    for i,t in enumerate(lengths):
        n = len(colors)
        colors.extend(pathwitness(template,i,t))
        path = [A[i],*range(n,n+t),A[(i+1)%5]]
        faces.extend((u,v,B[i]) for u,v in zip(path,path[1:]))
    g = adj(faces)
    assert all(len({colors[u] for u in ns}) >= min(3,len(ns)) for ns in g)
    assert all(len({colors[u] for u in f}) == 3 for f in cap+belt)
print("actual core neighborhoods + ten rainbow old faces passed for all 1024 length vectors in {0,1,2,3}^5")
```
