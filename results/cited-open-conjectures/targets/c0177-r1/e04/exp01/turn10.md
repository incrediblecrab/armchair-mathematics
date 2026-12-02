```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

S = (1, 1, 2, 3)
names = "ABCD"

def subdivide(g, u, v):
    r = len(g)
    g.remove_edge(u, v)
    g.add_edges_from(((u, r), (r, v)))
    return r

def fragment():
    g = nx.from_graph6_bytes(b"KIOgcUC_`_?F")
    r = subdivide(g, 0, 9)
    t = subdivide(g, 1, 2)
    h = nx.from_graph6_bytes(b"KJ?kcS?QK@?d")
    a = subdivide(h, 4, 7)
    offset = len(g)
    f = nx.disjoint_union(g, h)
    f.add_edge(t, offset + a)
    return f, r

# Count labelled colourings, with no A/B symmetry reduction and no SAT
# auxiliaries. At each branch assign one still-uncoloured vertex and delete
# precisely the forbidden same-colour choices in its BFS ball.
def profile_counts(g, r):
    n = len(g)
    ds = dict(nx.all_pairs_shortest_path_length(g))
    full = (1 << n) - 1
    balls = [[sum(1 << w for w in range(n) if ds[v][w] <= s)
              for v in range(n)] for s in S]
    result = Counter()
    paint = [0] * 4
    def visit(left, dom):
        if not left:
            p = tuple(min([s] + [ds[r][v] for v in range(n) if paint[c] >> v & 1])
                      for c, s in enumerate(S))
            result[p] += 1
            return
        a, b, c, d = dom
        if left & ~(a | b | c | d):
            return
        two = (a & b) | (c & d) | ((a | b) & (c | d))
        three = (a & b & (c | d)) | (c & d & (a | b))
        cand = (left & ~two) or (left & ~three) or (left & ~(a & b & c & d)) or left
        bit = cand & -cand
        v = bit.bit_length() - 1
        for color in range(4):
            if dom[color] & bit:
                nxt = dom[:]
                nxt[color] &= ~balls[color][v]
                paint[color] |= bit
                visit(left ^ bit, nxt)
                paint[color] ^= bit
    visit(full, [full] * 4)
    return result

f, r = fragment()
assert nx.is_connected(f) and sorted(dict(f.degree()).values()) == [2] + [3] * 26
cnt = profile_counts(f, r)
print("Fragment order / root / total labelled colourings:", len(f), r, sum(cnt.values()))
print("Exact profile multiplicities:", sorted(cnt.items()))

joined = nx.disjoint_union(f, f)
t = len(f) + r
joined.add_edge(r, t)
mat = [[0] * 4 for _ in range(4)]
for p, q in product(cnt, repeat=2):
    if all(x + 1 + y > s for x, y, s in zip(p, q, S)):
        mat[p.index(0)][q.index(0)] += cnt[p] * cnt[q]
print("Self-join labelled colouring counts by ordered root colours A,B,C,D:", mat)
total = sum(map(sum, mat))
print("Colouring pairs before the join / surviving the join:", sum(cnt.values())**2, total)
assert total and all(bool(mat[i][j]) == ((i == 2) != (j == 2))
                     for i in range(4) for j in range(4))

witness = "BABBBCCAADABADACADABBCABBCBBBAACBBAAACBCDACADABBCABBCB"
assert len(witness) == len(joined)
ds = dict(nx.all_pairs_shortest_path_length(joined))
for i, s in enumerate(S):
    vs = [v for v in joined if witness[v] == names[i]]
    mind = min((ds[u][v] for u, v in combinations(vs, 2)), default=float("inf"))
    assert mind > s
    print("Witness class / size / minimum original-graph distance:", names[i], len(vs), mind)
print("Witness bridge colours:", witness[r], witness[t])
```
