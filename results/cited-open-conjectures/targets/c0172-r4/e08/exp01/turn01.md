```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import perm
import networkx as nx

H = nx.from_graph6_bytes(b"Q|eKKE@_M?gBTD[?b_OKC?kcB_G")
ok, emb = nx.check_planarity(H)
assert ok
seen = set()
faces = []
for a in emb:
    for b in emb[a]:
        if (a, b) not in seen:
            faces.append(tuple(sorted(emb.traverse_face(a, b, seen))))
assert len(faces) == 32 and all(len(f) == 3 for f in faces)
G = H.copy()
G.remove_node(7)
U = {6, 8, 17}
F = sorted(f for f in faces if not (set(f) & (U | {7})))
assert len(F) == 21 and set().union(*map(set, F)) == set(G) - U
E = [(i, j) for i, j in combinations(range(len(F)), 2)
     if len(set(F[i]) & set(F[j])) == 2]
adj = [0] * len(F)
for i, j in E:
    adj[i] |= 1 << j
    adj[j] |= 1 << i

@lru_cache(None)
def matching_sizes(S):
    if not S:
        return (1,)
    x = S & -S
    T = S ^ x
    out = list(matching_sizes(T))
    choices = T & adj[x.bit_length() - 1]
    while choices:
        y = choices & -choices
        choices ^= y
        for k, n in enumerate(matching_sizes(T ^ y), 1):
            if k == len(out):
                out.append(0)
            out[k] += n
    return tuple(out)

print("marked faces (indices start at 0):", F)
print("adjacent pairs:", len(E), "matching counts by size:", matching_sizes((1 << len(F)) - 1))
print("untouched neighborhoods:", {v: sorted(G[v]) for v in sorted(U)})

# Count the empty matching independently by color-permutation orbits.
must = {v: set() for v in G}
for f in F:
    for a, b in combinations(f, 2):
        must[a].add(b)
        must[b].add(a)
order = []
while len(order) < len(G):
    v = max(set(G) - set(order),
            key=lambda v: (len(must[v] & set(order)), len(must[v]), -v))
    order.append(v)
colors = {}
totals = Counter()
witness = None
def visit(t, used):
    global witness
    if t == len(order):
        if all(len({colors[a] for a in G[v]}) >= min(3, len(G[v])) for v in U):
            weight = perm(4, used)
            totals["all"] += weight
            if all(colors[a] != colors[b] for a, b in G.edges):
                totals["proper"] += weight
            if witness is None:
                witness = "".join(str(colors[a]) for a in sorted(G))
        return
    v = order[t]
    banned = {colors[a] for a in must[v] if a in colors}
    for c in range(min(used + 1, 4)):
        if c not in banned:
            colors[v] = c
            visit(t + 1, max(used, c + 1))
            del colors[v]
visit(0, 0)
print("empty matching labeled core maps:", totals["all"], "proper:", totals["proper"],
      "first witness:", witness)
assert totals["all"] == 67968 and totals["proper"] == 0

# Check the local reduction against the open-neighborhood definition,
# distinguishing internal satisfaction from satisfaction of the whole patch.
W = nx.cycle_graph(4)
for i in range(4):
    j = (i + 1) % 4
    W.add_edge(4, i)
    W.add_edges_from((5 + i, a) for a in (4, i, j))
N = [tuple(W[v]) for v in range(9)]
internal, standalone = set(), set()
for c in product(range(4), repeat=9):
    if all(len({c[a] for a in N[v]}) >= 3 for v in range(4, 9)):
        internal.add(c[:4])
        if all(len({c[a] for a in N[v]}) >= 3 for v in range(4)):
            standalone.add(c[:4])
predicted = {c for c in product(range(4), repeat=4)
             if all(c[i] != c[(i+1) % 4] for i in range(4))
             and (c[0] == c[2] or c[1] == c[3])}
assert internal == standalone == predicted
print("exact rim tuples, internal-only and whole-patch:", len(internal), len(standalone))
```
