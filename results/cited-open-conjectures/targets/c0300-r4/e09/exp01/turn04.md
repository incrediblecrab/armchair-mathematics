```python
from collections import Counter
from functools import lru_cache
from itertools import combinations
import networkx as nx

# Check the cyclic-order step in the <=4-port pruning rule. A split of
# the apex of a planar star must assign consecutive spokes to each end
# of the new P3. Adjacent ports may not be assigned to the same end.
for r in range(5):
    pairs = list(combinations(range(r), 2))
    matchings = 0
    for m in range(1 << len(pairs)):
        edges = [e for i, e in enumerate(pairs) if m >> i & 1]
        if len({v for e in edges for v in e}) != 2 * len(edges):
            continue
        matchings += 1
        found = False
        for start in range(max(1, r)):
            order = [(start + i) % r for i in range(r)]
            for cut in range(max(0, r-2), min(2, r)+1):
                left = set(order[:cut])
                if all((v in left) != (w in left) for v, w in edges):
                    found = True
        assert found, (r, edges)
    print("spokes", r, "port matchings admitting a valid planar split", matchings)

# Sharp connected near-miss for the same order-32 triple test.
G = nx.Graph()
for j in range(4):
    a = 8*j
    for path in ((0,1,2,3,0), (0,4,5,2), (1,6,7,3)):
        nx.add_path(G, [a+v for v in path])
    if j:
        G.add_edge(a-1, a+4)
assert nx.is_connected(G) and nx.check_planarity(G)[0]
assert max(dict(G.degree()).values()) == 3 and not any(nx.triangles(G).values())
A = [sum(1 << w for w in G[v]) for v in range(32)]

@lru_cache(None)
def alpha(s):
    if not s:
        return 0
    b = s & -s
    return max(alpha(s ^ b), 1 + alpha(s & ~(b | A[b.bit_length()-1])))

full = (1 << 32)-1
k = alpha(full)
def can_extend(T):
    if any(G.has_edge(x, y) for x, y in combinations(T, 2)):
        return False
    s = full
    for v in T:
        s &= ~(A[v] | (1 << v))
    return len(T) + alpha(s) == k

bad_pairs = [p for p in combinations(range(32), 2)
             if not G.has_edge(*p) and not can_extend(p)]
hist = Counter()
for T in combinations(range(32), 3):
    # Direct exact weighted optimization: condition on I intersect T = S.
    outside = full ^ sum(1 << v for v in T)
    M = 0
    for r in range(4):
        for S in combinations(T, r):
            if any(G.has_edge(x,y) for x,y in combinations(S, 2)):
                continue
            s = outside
            for v in S:
                s &= ~A[v]
            M = max(M, 3*r + 2*alpha(s))
    hist[M] += 1
    if T == (0,1,2):
        witness = tuple(8*j+v for j in range(4) for v in (0,2,6))
        assert not any(G.has_edge(x,y) for x,y in combinations(witness,2))
        assert 2*len(witness)+len(set(witness).intersection(T)) == M
        print("explicit triple", T, "W", 67, "M", M, "attaining set", witness)
print("connected example: vertices", len(G), "edges", G.number_of_edges(),
      "alpha", k, "nonedges in no maximum set", bad_pairs,
      "exact weighted maxima over all triples", sorted(hist.items()))
```
