```python
from collections import Counter
from functools import cache
from itertools import permutations, product
import networkx as nx

lines = ((0,1,2), (0,3,4), (0,5,6), (1,3,5),
         (1,4,6), (2,3,6), (2,4,5))
H = nx.Graph((p, 7+i) for i, line in enumerate(lines) for p in line)
palette = set(range(4))

def check(G, c, root=None, exterior=None):
    assert set(c) == set(G) - {root}
    if root is not None:
        assert set(exterior) == set(G[root])
    for v in c:
        seen = {c[w] if w != root else exterior[v] for w in G[v]}
        assert c[v] not in seen and len(seen) == 2

def rooted(G, r, x, E):
    ports = set(G[r])
    assert set(E) == ports and len(set(E.values())) == 2 and x not in E.values()
    spare, = palette - {x} - set(E.values())
    retained = set().union(*(set(G[t]) for t in ports)) - {r}
    c = {v: x if v in ports else spare for v in set(G) - retained - {r}}
    for v in retained:
        t, = ports.intersection(G[v])
        c[v], = set(E.values()) - {E[t]}
    return c

def states(ports):
    for x in range(4):
        for e in product(sorted(palette - {x}), repeat=3):
            if len(set(e)) == 2:
                yield x, dict(zip(sorted(ports), e))

# Independent exhaustive count, not restricted to the proposed construction.
def fixed_port_count(e):
    E = dict(enumerate(e))
    count = Counter()
    for q in product(range(4), repeat=4):
        points = dict(enumerate((0,0,0) + q))
        seen = [{points[v] for v in line} for line in lines[1:]]
        if any(len(s) != 2 for s in seen):
            continue
        for ell in product(*(sorted(palette - s) for s in seen)):
            c = {**points, **dict(zip(range(8,14), ell))}
            if all(len({c[w] if w != 7 else E[v] for w in H[v]}) == 2
                   for v in points):
                check(H, c, 7, E)
                count[len(set(c.values()) | set(e))] += 1
    return dict(sorted(count.items()))

for e in [(1,1,1), (1,1,2), (1,2,3)]:
    print("H-line, P=000, E=", e, "exact counts by palette size:", fixed_port_count(e))

n = 0
for r in H:
    for x, E in states(H[r]):
        c = rooted(H, r, x, E)
        assert all(c[t] == x for t in H[r])
        check(H, c, r, E)
        n += 1
print("Single rooted Heawood: verified states over all roots:", n)

# All six joins at a fixed pair of vertices (H is vertex-transitive).
# The new root can be on either side, including next to a deleted join vertex.
K = nx.relabel_nodes(H, lambda v: v+14)
a, b = 7, 21
counts = Counter()
for order in permutations(sorted(K[b])):
    link = dict(zip(sorted(H[a]), order))
    reverse = {v:u for u,v in link.items()}
    J = nx.compose(H, K)
    J.remove_nodes_from((a,b))
    J.add_edges_from(link.items())
    for A, s, B, t, f, side in [(H,a,K,b,link,"A"), (K,b,H,a,reverse,"B")]:
        for r in set(A) - {s}:
            for x, E in states(J[r]):
                oldE = {u: E[f[r]] if u == s else E[u] for u in A[r]}
                c = rooted(A, r, x, oldE)
                insertE = {f[u]: oldE[s] if u == r else c[u] for u in A[s]}
                inserted = rooted(B, t, c.pop(s), insertE)
                c.update(inserted)
                assert all(c[u] == x for u in J[r])
                check(J, c, r, E)
                counts[side, s in A[r]] += 1
print("Double Heawood: verified states by (root side, adjacent to join):",
      sorted(counts.items()))

# Target connectivity two explicitly: k copies of H, replace each edge
# (point 0, line 7) by (point 0 in copy i, line 7 in copy i+1 mod k).
# Count matching signs directly in the full biadjacency matrix.
def matching_signs(G, left):
    right = {v:j for j,v in enumerate(sorted(set(G)-set(left)))}
    rows = [sum(1 << right[v] for v in G[u]) for u in sorted(left)]
    @cache
    def rec(used):
        i = used.bit_count()
        if i == len(rows):
            return 1, 0
        pos = neg = 0
        avail = rows[i] & ~used
        while avail:
            bit = avail & -avail
            avail ^= bit
            p, n = rec(used | bit)
            if (used >> bit.bit_length()).bit_count() % 2:
                p, n = n, p
            pos += p
            neg += n
        return pos, neg
    return rec(0)

seed = (1,1,2,0,0,0,0, 0,2,2,2,2,1,1)
check(H, dict(enumerate(seed)))
for k in range(1,6):
    G = nx.Graph()
    for i in range(k):
        G.add_edges_from((14*i+u,14*i+v) for u,v in H.edges())
        G.remove_edge(14*i,14*i+7)
    G.add_edges_from((14*i,14*((i+1)%k)+7) for i in range(k))
    assert nx.is_bipartite(G) and all(d == 3 for _,d in G.degree())
    conn = nx.node_connectivity(G)
    assert conn == (3 if k == 1 else 2)
    left = [14*i+j for i in range(k) for j in range(7)]
    pos, neg = matching_signs(G, left)
    assert pos+neg == 16**k+8**k
    assert (pos*neg == 0) == (k % 2 == 1)
    check(G, {v:seed[v%14] for v in G})
    print(f"necklace k={k}: connectivity={conn}, matching signs=({pos},{neg}), "
          f"|det|={abs(pos-neg)}, permanent={pos+neg}, verified minimum=3")
```
