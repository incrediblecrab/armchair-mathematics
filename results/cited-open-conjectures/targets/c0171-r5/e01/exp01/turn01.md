```python
from collections import Counter, deque
from functools import lru_cache
from math import isqrt
import networkx as nx
import sympy as sp

# Exact shortest-path lower bounds. A state remembers the last three layer
# types, the maximum width, and whether a selectable bridge has appeared.
W, Q = 5, 10**12
T = [(0, 0)] + [(s, a) for s in range(1, W+1) for a in range(1, s+1)]
single = 1

@lru_cache(None)
def inv(p):
    return isqrt(Q*Q // p)  # floor(Q/sqrt(p))

@lru_cache(None)
def transitions(p, x, y):
    P, A = T[p]
    X, B = T[x]
    Y, C = T[y]
    out = []
    for z, (Z, D) in enumerate(T):
        if not z and y != single:
            continue
        dx, ex, dy, ey = P+Y, A+C, X+Z, B+D
        bridge = bool(p and z and x == y == single)
        kind = (2 if dx > 2 and dy > 2 else 1) if bridge else 0
        if bridge:
            # Always select: the gain is nonnegative. One more subdivision
            # on a selected bridge fixes parity at zero additional gap cost.
            cost = inv(2*dx) + inv(2*dy) - Q
        else:
            cost = (B*C*inv(dx*dy) + B*(Y-C)*inv(dx*ey)
                    + (X-B)*C*inv(ex*dy) - Q//2)
        out.append((z, Z, kind, cost))
    return out

dist, witness, best = {}, {}, {}
for y in range(1, len(T)):
    u = (0, single, y, T[y][0], 0)
    dist[u], witness[u] = -Q//2, (single, y)
queue = deque(dist)
pending = set(queue)
while queue:
    u = queue.popleft()
    pending.remove(u)
    p, x, y, w, b = u
    for z, Z, kind, cost in transitions(p, x, y):
        val = dist[u] + cost
        ww, bb = max(w, Z), max(b, kind)
        if not z:
            if ww > 1 and bb and val < best.get((ww, bb), (10**30,))[0]:
                best[ww, bb] = val, witness[u]
            continue
        v = (x, y, z, ww, bb)
        if val < dist.get(v, 10**30):
            dist[v], witness[v] = val, witness[u] + (z,)
            if v not in pending:
                queue.append(v)
                pending.add(v)

def verify(seq):
    layers = [T[i] for i in seq]
    J = [i for i in range(1, len(seq)-2) if seq[i] == seq[i+1] == single]
    final = []
    for i, t in enumerate(layers):
        final.append(t)
        if i in J:
            final.append((1, 1))
            if i == J[0] and (len(seq)-1+len(J)) % 2 == 0:
                final.append((1, 1))
    G = nx.Graph()
    for i, ((s,a),(t,b)) in enumerate(zip(final, final[1:])):
        G.add_edges_from(((i,u),(i+1,v)) for u in range(s) for v in range(t)
                         if u < a or v < b)
    h = Counter(G.degree[u]*G.degree[v] for u,v in G.edges)
    r = nx.radius(G)
    assert r == len(final)//2 and len(final) % 2 == 0
    gap = sum(c/sp.sqrt(p) for p,c in h.items()) - r
    return layers, J, r, sorted(h.items()), gap

print("Q =", Q, "reachable states =", len(dist))
print("Rows: exact maximum width, bridge kind (2 = positive gain available),",
      "certified gap lower bound numerator, witness gap, base span")
for key, (val, seq) in sorted(best.items()):
    layers, J, r, h, gap = verify(seq)
    print(key, val, gap, len(seq)-1)
for b in (1, 2):
    val, seq = min(v for (w, bb), v in best.items() if bb == b)
    print("Closest witness, kind", b, ":", verify(seq))
```
