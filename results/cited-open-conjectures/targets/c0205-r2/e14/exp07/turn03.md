```python
from itertools import combinations
from collections import Counter
import networkx as nx

P = (38, 37, 88, 112, 78, 89, 27)
H = [(7, 0)]
for i, j in ((0, 1), (1, 2), (2, 3), (4, 5), (5, 6)):
    H.extend(((7+i, j), (7+j, i)))
E = set(H) | {(i, 7+i) for i in range(4)}
for i, row in enumerate(P):
    for j in range(7):
        if row >> j & 1:
            E.update(((i, j), (7+j, 7+i)))

def adj(n, edges):
    a, r = [0]*n, [0]*n
    for u, v in edges:
        a[u] |= 1 << v
        r[v] |= 1 << u
    return a, r

def flood(a, start, live):
    todo = seen = start
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & live & ~seen
        todo = (todo ^ b) | new
        seen |= new
    return seen

def strong(a, r, S):
    live = ((1 << len(a))-1) ^ S
    b = live & -live
    return flood(a, b, live) == live and flood(r, b, live) == live

cuts = [[sum(1 << i for i in t) for t in combinations(range(14), size)]
        for size in range(4)]
masks = {}
for m in combinations(range(11), 4):
    T = [H[i][0] for i in m]
    B = [H[i][1] for i in m]
    if len(set(T)) != 4 or len(set(B)) != 4:
        continue
    local = E - {H[i] for i in m}
    retained = [i for i in range(11) if i not in m]
    for i in retained:
        u, v = H[i]
        a, _ = adj(14, local - {H[i]})
        endpoints = (1 << u) | (1 << v)
        if not any(not S & endpoints and
                   not flood(a, 1 << u, 16383 ^ S) & (1 << v) for S in cuts[3]):
            break
    else:
        masks[m] = (local, retained, T, B)
assert len(masks) == 29

# Independent wiring-uniform replay. With <=3 total deletions at least one
# copy loses <=1 vertex. If that copy is strong, contract it to relay 14.
# One outside deletion can disable at most one incident port: its four
# entry heads are X vertices and its four exit tails are Y vertices.
bare_total, bare_fail = Counter(), Counter()
relay_total, relay_fail = Counter(), Counter()
first = {}
for m, (local, retained, T, B) in masks.items():
    for edge_id in [-1] + retained:
        e_set = local if edge_id == -1 else local - {H[edge_id]}
        kind = "intact" if edge_id == -1 else "one retained arc removed"
        a, r = adj(14, e_set)
        for size in range(4):
            key = kind, size
            bare_total[key] += len(cuts[size])
            bare_fail[key] += sum(not strong(a, r, S) for S in cuts[size])
        ports = [(u, 14) for u in T] + [(14, v) for v in B]
        for size in (2, 3):
            # Two local deletions permit zero or one outside deletion.
            # Three local deletions leave the entire outside copy intact.
            for lost in (range(-1, 8) if size == 2 else (-1,)):
                key = kind, size, lost != -1
                a, r = adj(15, e_set | {e for j, e in enumerate(ports) if j != lost})
                for S in cuts[size]:
                    relay_total[key] += 1
                    if not strong(a, r, S):
                        relay_fail[key] += 1
                        first.setdefault(key, (m, edge_id, S, lost))

print("bare copy (kind, deletion size): failed / tested")
for key, n in sorted(bare_total.items()):
    print(key, bare_fail[key], n)
print("contracted copy (kind, local deletion size, one disabled port): failed / tested")
for key, n in sorted(relay_total.items()):
    print(key, relay_fail[key], n)
uniform = (all(not bare_fail[k] for k in bare_total if k[1] <= 1)
           and not sum(relay_fail.values()))
print("wiring-uniform certificate:", uniform, "first exceptions:", first)
if uniform:
    # If each copy loses <=1, both are strong and at least two of the
    # four arcs in each direction survive. All other cases used the relay.
    per_wiring = sum(__import__("math").comb(28, s) for s in range(4))
    wirings = len(masks)**2 * 24**2
    print("deletion sets per wiring:", per_wiring,
          "covered (wiring,S) pairs for each intact or single-arc case:", wirings*per_wiring)

m = (0, 3, 5, 7)
local = masks[m][0]
D = local | {(u+14, v+14) for u, v in local}
for i in m:
    u, v = H[i]
    D.update(((u, v+14), (u+14, v)))
u, v = H[1]
g = nx.DiGraph()
g.add_edges_from(sorted(D - {(u, v)}))
paths = list(nx.node_disjoint_paths(g, u, v, cutoff=4))
interiors = [w for p in paths for w in p[1:-1]]
assert len(paths) == 4 and len(set(interiors)) == len(interiors)
assert all(p[0] == u and p[-1] == v and
           all(e in D - {(u, v)} for e in zip(p, p[1:])) for p in paths)
def label(z):
    return "AB"[z//14] + ":" + "xy"[z%14//7] + str(z%7)
print("identity-wiring example, four bypasses for", label(u), "->", label(v))
for p in paths:
    print(" ".join(map(label, p)))
```
