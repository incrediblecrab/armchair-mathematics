```python
from collections import Counter, deque
from functools import cache
from itertools import permutations
import networkx as nx

# Core: the cube, as K4,4 minus its diagonal matching.
edges = [(i, 4+j) for i in range(4) for j in range(4) if i != j]
C = nx.Graph(edges)
lines = ((0,1,2), (0,3,4), (0,5,6), (1,3,5),
         (1,4,6), (2,3,6), (2,4,5))
H = nx.Graph((p, 7+i) for i,line in enumerate(lines) for p in line)
seed = (1,1,2,0,0,0,0, 0,2,2,2,2,1,1)

def check(G, c):
    assert set(G) == set(c) and set(c.values()) <= set(range(4))
    for v in G:
        seen = {c[u] for u in G[v]}
        assert c[v] not in seen and len(seen) == 2

def parity(p):
    return sum(a > b for i,a in enumerate(p) for b in p[i+1:]) % 2

cm = [p for p in permutations(range(4)) if all(i != j for i,j in enumerate(p))]
hm = [p for p in permutations(range(7)) if all(i in lines[j] for i,j in enumerate(p))]
hsign, = {parity(p) for p in hm}
use = sum(p[0] == 0 for p in hm)
avoid = len(hm) - use
check(H, dict(enumerate(seed)))

def mixed_colour(m, n):
    inv = {j:i for i,j in enumerate(m)}
    D = nx.DiGraph()
    D.add_edges_from((i, inv[v-4]) for i,v in edges if v-4 != m[i])
    assert nx.is_strongly_connected(D)
    f = [inv[j] for j in n]
    unseen = set(range(4))
    while unseen:
        u = min(unseen)
        cycle = []
        while u in unseen:
            unseen.remove(u)
            cycle.append(u)
            u = f[u]
        if len(cycle) % 2 == 0:
            break
    else:
        raise AssertionError("opposite signs without an even cycle")

    def extend(A):
        b = {v:i%2 for i,v in enumerate(cycle)}
        todo = deque(cycle)
        while todo:
            u = todo.popleft()
            for v in sorted(A[u]):
                if v not in b:
                    b[v] = 1-b[u]
                    todo.append(v)
        assert all(any(b[u] != b[v] for u in A.predecessors(v)) for v in A)
        return b

    left = extend(D)
    right = extend(D.reverse(copy=False))
    return {**left, **{4+m[i]:2+right[i] for i in right}}

n_pairs = 0
for m in cm:
    for n in cm:
        if parity(m) != parity(n):
            cube_colour = mixed_colour(m,n)
            check(C, cube_colour)
            n_pairs += 1
print("Cube: ordered opposite-sign pairs yielding verified 4-colourings:", n_pairs)
print("Core colouring in vertex order:", ''.join(str(cube_colour[i]) for i in range(8)))

# For each marked edge lr insert a fresh H minus edge (0,7),
# replacing lr by l--7 and 0--r. Marks may meet at a core vertex.
def expand(mask):
    G = C.copy()
    c = cube_colour.copy()
    left = list(range(4))
    off = 8
    for i,(l,r) in enumerate(edges):
        if not (mask >> i & 1):
            continue
        G.remove_edge(l,r)
        G.add_edges_from((off+u,off+v) for u,v in H.edges())
        G.remove_edge(off,off+7)
        G.add_edges_from(((l,off+7),(off,r)))
        spare = min(set(range(4)) - {c[l],c[r]})
        rename = (c[r],c[l],spare)
        c.update({off+j:rename[t] for j,t in enumerate(seed)})
        left.extend(range(off,off+7))
        off += 14
    return G,c,left

# Independent signed-permanent calculation on the actual expanded graph.
def direct_signs(G,left):
    right = {u:i for i,u in enumerate(sorted(set(G)-set(left)))}
    rows = [sum(1 << right[u] for u in G[v]) for v in left]
    full = (1 << len(rows))-1
    future = [0]*(len(rows)+1)
    for i in reversed(range(len(rows))):
        future[i] = future[i+1] | rows[i]

    @cache
    def rec(used):
        i = used.bit_count()
        if (used | future[i]) != full:
            return 0,0
        if used == full:
            return 1,0
        pos = neg = 0
        free = rows[i] & ~used
        while free:
            bit = free & -free
            free ^= bit
            a,b = rec(used | bit)
            if (used >> bit.bit_length()).bit_count() % 2:
                a,b = b,a
            pos += a
            neg += b
        return pos,neg

    out = rec(0)
    rec.cache_clear()
    return out

core_terms = [(sum(1 << edges.index((i,4+j)) for i,j in enumerate(p)),parity(p))
              for p in cm]
hist = Counter()
samples = {}
for mask in range(1 << len(edges)):
    s = mask.bit_count()
    counts = [0,0]
    # Project each perfect matching onto its core matching. A selected
    # marked edge crosses two matched images, contributing one transposition.
    for M,sign in core_terms:
        k = (M & mask).bit_count()
        counts[(sign + s*hsign + k) % 2] += use**k * avoid**(s-k)
    if min(counts) != 0:
        continue
    G,c,left = expand(mask)
    assert nx.is_bipartite(G) and all(d == 3 for _,d in G.degree())
    l,r = next(e for i,e in enumerate(edges) if mask >> i & 1)
    assert nx.is_biconnected(G) and not nx.is_connected(G.subgraph(set(G)-{l,r}))
    assert direct_signs(G,left) == tuple(counts)
    check(G,c)
    hist[s] += 1
    samples.setdefault(s, (tuple(e for i,e in enumerate(edges) if mask >> i & 1),
                           len(G), tuple(counts)))
print("All 4096 labelled mark sets: same-sign counts by number of marks:",
      sorted(hist.items()))
print("Verified connectivity exactly two and four-colouring, with direct sign counts:",
      sum(hist.values()))
s = min(samples)
print("Smallest same-sign example (marked edges, graph order, (+,-) matchings):", samples[s])
```
