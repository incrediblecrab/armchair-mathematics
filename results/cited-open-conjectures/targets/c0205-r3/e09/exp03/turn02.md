```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

n = 19
V = (1 << n) - 1
A, B, T = 255, 255 << 8, 7 << 16
R, C = B | T, A | T

def bits(m):
    while m:
        z = m & -m
        yield z.bit_length() - 1
        m ^= z

def bm(xs):
    return sum(1 << x for x in xs)

def invariant(p):
    x = 0
    for j in range(3):
        h, k = [i for i in range(3) if i != j]
        x |= (p[h] ^ p[k]) & (1 << j)
    return x

patterns = {}
for p in product(*[[x for x in range(8) if not (x >> i) & 1] for i in range(3)]):
    c = min(tuple((p[i] ^ t) & ~(1 << i) for i in range(3)) for t in range(8))
    key = invariant(p)
    assert patterns.setdefault(key, c) == c
assert len(set(patterns.values())) == len(patterns) == 8

def light(a, b):
    g = nx.DiGraph()
    g.add_nodes_from(range(n))
    for side, key in enumerate((a, b)):
        for i, cut in enumerate(patterns[key]):
            for x in range(8):
                if x & (1 << i):
                    continue
                u, v, t = 8*side+x, 8*side+(x ^ (1 << i)), 16+i
                if x == cut:
                    g.add_edges_from(((u,t),(v,t)) if side == 0 else ((t,u),(t,v)))
                else:
                    g.add_edges_from(((u,v),(v,u)))
    assert g.number_of_edges() == 48
    return g

# Independent replay: enumerate BOTH shores without assuming the shore rule.
# In a failed cut no fixed arc may cross, so each SCC of L-S is wholly on one shore.
H = Counter()
simple = Counter()
side_types = Counter()
bad = []
min_by_pair = {}
for a, b in product(range(8), repeat=2):
    g = light(a, b)
    r = {u: 4-g.out_degree(u) for u in bits(R)}
    c = {v: 4-g.in_degree(v) for v in bits(C)}
    assert sum(r.values()) == sum(c.values()) == 20
    hist = Counter()
    adj = [bm(g.successors(u)) for u in range(n)]
    for s1, s2 in combinations(range(n), 2):
        live = V ^ (1 << s1) ^ (1 << s2)
        unions = [(0, 0)]
        for comp in nx.strongly_connected_components(g.subgraph(list(bits(live)))):
            p, q = bm(comp), 0
            for u in comp:
                q |= adj[u] & live
            unions += [(u | p, v | q) for u, v in unions]
        for U, out in unions:
            W = live ^ U
            if U.bit_count() < 2 or W.bit_count() < 2 or out & W:
                continue
            I, J = U & R, W & C
            side_types[not bool(U & A), not bool(W & B)] += 1
            ii, jj = list(bits(I)), list(bits(J))
            # All three terms lower-bound the number of selected heavy arcs I -> J:
            # total margins, then simple-graph capacities separately at rows and columns.
            balance = sum(r[u] for u in ii) + sum(c[v] for v in jj) - 20
            nc, nr = (C ^ J).bit_count(), (R ^ I).bit_count()
            row = sum(max(0, r[u] - nc + int(u >= 16)) for u in ii)
            col = sum(max(0, c[v] - nr + int(v >= 16)) for v in jj)
            h = max(0, balance, row, col)
            hist[h] += 1
            simple[balance] += 1
            if h < 2 and len(bad) < 3:
                bad.append((a,b,s1,s2,U,W,balance,row,col))
    H.update(hist)
    min_by_pair[a,b] = min(hist, default=None)
print("All 64 pattern pairs, two deleted vertices, non-singleton light-free cuts:", sum(H.values()))
print("Shore types (U avoids A, W avoids B):", dict(side_types))
print("Margin-balance histogram:", sorted(simple.items()))
print("Combined lower-bound histogram:", sorted(H.items()))
print("Distribution of per-pair minima:", Counter(min_by_pair.values()), "exceptions:", bad)

# Direct checks on the recorded completion, with no restriction on the separator.
d = [458752,65576,131144,134,262240,146,148,104,15,10245,18449,34305,
     24642,37408,37904,26752,393984,328960,200960]
g = nx.DiGraph()
g.add_nodes_from(range(n))
g.add_edges_from((u,v) for u, m in enumerate(d) for v in bits(m))
l = light(0,0)
heavy = set(g.edges) - set(l.edges)
assert len(heavy) == 20 and set(l.edges) <= set(g.edges)
assert all((g.out_degree(v),g.in_degree(v)) ==
           ((3,4) if v<8 else (4,3) if v<16 else (4,4)) for v in g)
deletions = [s for k in range(3) for s in combinations(range(n), k)]

def check(graph):
    return sum(nx.is_strongly_connected(graph.subgraph(set(graph) - set(s)))
               for s in deletions)

base = check(g)
counts = Counter()
for u,v in list(g.edges):
    g.remove_edge(u,v)
    counts[(u,v) in heavy, check(g) == len(deletions)] += 1
    g.add_edge(u,v)
print("Direct example: base passed", base, "/", len(deletions),
      "; (heavy, still passes all 191) counts:", dict(counts))
```
