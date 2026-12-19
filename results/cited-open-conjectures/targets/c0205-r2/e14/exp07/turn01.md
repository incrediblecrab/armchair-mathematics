```python
from itertools import combinations
from collections import Counter
import networkx as nx

P = (38, 37, 88, 112, 78, 89, 27)
V = tuple(range(14))  # x_i = i, y_i = 7+i
H = [(7, 0)]
for i, j in ((0, 1), (1, 2), (2, 3), (4, 5), (5, 6)):
    H.extend(((7+i, j), (7+j, i)))
E = set(H) | {(i, 7+i) for i in range(4)}
for i, row in enumerate(P):
    for j in range(7):
        if row >> j & 1:
            E.update(((i, j), (7+j, 7+i)))

def rows(edges):
    a = [0]*14
    for u, v in edges:
        a[u] |= 1 << v
    return a

def reach(a, u, blocked):
    seen = todo = 1 << u
    while todo:
        b = todo & -todo
        new = a[b.bit_length()-1] & ~(seen | blocked)
        seen |= new
        todo = (todo ^ b) | new
    return seen

def bits(s):
    return sum(1 << i for i in s)

def label(u):
    return "xy"[u//7] + str(u%7)

full = (1 << 14)-1
a0, r0 = rows(E), rows((v, u) for u, v in E)
assert not any(u == v for u, v in E)
assert {e for e in E if a0[e[0]].bit_count() > 4 and r0[e[1]].bit_count() > 4} == set(H)
seed_checks = 0
for k in range(4):
    for s in combinations(V, k):
        b = bits(s)
        live = full ^ b
        root = (live & -live).bit_length()-1
        assert reach(a0, root, b) == reach(r0, root, b) == live
        seed_checks += 1
print("seed: arcs, deletion checks, (indegree,outdegree) histogram:",
      len(E), seed_checks, dict(Counter((r0[u].bit_count(), a0[u].bit_count()) for u in V)))
print("heavy arc IDs:", [(i, label(u), label(v)) for i, (u, v) in enumerate(H)])

cuts = [[bits(s) for s in combinations([w for w in V if w not in (u,v)], 3)] for u,v in H]
def sep(a, i):
    u,v = H[i]
    a[u] ^= 1 << v
    try:
        # A smaller separator can be padded to size 3 without touching u or v.
        return next((b for b in cuts[i] if not reach(a, u, b) & (1 << v)), None)
    finally:
        a[u] ^= 1 << v

print("seed heavy IDs with separator:", [i for i in range(len(H)) if sep(a0,i) is not None])
matches = {}
for m in combinations(range(len(H)), 4):
    removed = {H[i] for i in m}
    if len({u for u,v in removed}) != 4 or len({v for u,v in removed}) != 4:
        continue
    a = rows(E - removed)
    matches[m] = tuple(i for i in range(len(H)) if i not in m and sep(a, i) is None)

hist = Counter(map(len, matches.values()))
survivors = [m for m, obs in matches.items() if not obs]
print("labeled punctures:", len(matches))
print("number of retained arcs with four local bypasses -> puncture count:", sorted(hist.items()))
print("survivors:", len(survivors), survivors)
print("ordered wirings before / after sieve:", len(matches)**2 * 576, len(survivors)**2 * 576)

# Produce independently checkable four-path certificates, shared across punctures
# whenever the removed arcs are disjoint from the heavy arcs used by the paths.
rejected = {m for m in matches if matches[m]}
if rejected:
    packs = {}
    hid = {e:i for i,e in enumerate(H)}
    for m in sorted(rejected):
        for i in matches[m]:
            u,v = H[i]
            edges = E - {H[j] for j in (*m, i)}
            g = nx.DiGraph()
            g.add_nodes_from(V)
            g.add_edges_from(sorted(edges))
            paths = tuple(tuple(p) for p in nx.node_disjoint_paths(g, u, v, cutoff=4))
            assert len(paths) == 4 and all(p[0] == u and p[-1] == v for p in paths)
            interior = [w for p in paths for w in p[1:-1]]
            assert len(set(interior)) == len(interior)
            used = {e for p in paths for e in zip(p,p[1:])}
            assert used <= edges
            forbidden = frozenset({i} | {hid[e] for e in used if e in hid})
            packs.setdefault(forbidden, (i, paths))
    left = set(rejected)
    cover = []
    while left:
        f = max(packs, key=lambda f: sum(f.isdisjoint(m) for m in left))
        covered = {m for m in left if f.isdisjoint(m)}
        assert covered
        left -= covered
        cover.append((f, *packs[f], len(covered)))
    print("verified path packs covering all rejected punctures:", len(cover))
    for f, i, paths, count in cover:
        print("arc", i, "avoid removing IDs", sorted(f), "newly covered", count,
              "paths", ["-".join(map(label,p)) for p in paths])
```
