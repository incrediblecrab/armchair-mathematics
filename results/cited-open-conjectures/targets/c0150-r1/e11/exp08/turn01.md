```python
from functools import cache
from itertools import product
from math import prod
import networkx as nx

P = 998244353
words = list(product((0, 1), repeat=4))

def rooted(g, r, parent=None):
    return tuple(sorted(rooted(g, v, r) for v in g[r] if v != parent))

@cache
def order(t):
    return 1 + sum(map(order, t))

def parity_trees(pairs):
    bins = [[], []]
    for w in words:
        b = tuple(sorted(pair[bit] for pair, bit in zip(pairs, w)))
        bins[sum(w) % 2].append(b)
    return tuple(tuple(sorted(side)) for side in bins)

def matchings(ids):
    if not ids:
        yield ()
        return
    for j in range(1, len(ids)):
        for rest in matchings(ids[1:j] + ids[j+1:]):
            yield ((ids[0], ids[j]),) + rest

free5 = list(nx.nonisomorphic_trees(5))
types = sorted({rooted(g, r) for g in free5 for r in g})
assert len(types) == 9
inventory = []
for omitted in range(9):
    for m in matchings(tuple(i for i in range(9) if i != omitted)):
        trees = parity_trees([(types[a], types[b]) for a, b in m])
        inventory.append((m, trees))
assert len(inventory) == 945
assert len({t for _, pair in inventory for t in pair}) == 1890
assert all(order(t) == 169 for _, pair in inventory for t in pair)

# Each coordinate s uses two paths on 0,...,s-1 and s,...,2s-1.
# Join the first vertex of the first path to the second of the second.
reroot = []
for s in (3, 4, 5, 6):
    g = nx.disjoint_union(nx.path_graph(s), nx.path_graph(s))
    g.add_edge(0, s+1)
    pair = (rooted(g, 0), rooted(g, s+1))
    assert pair[0] != pair[1]
    reroot.append(pair)
cut_trees = parity_trees(reroot)
assert cut_trees[0] != cut_trees[1] and all(order(t) == 297 for t in cut_trees)

def evaluator(q):
    p = [None] + [pow((1 - pow(q, j, P)) % P, -1, P) for j in range(1, 298)]

    @cache
    def factor(t):
        # Return coefficients of S_t - B_t(z); its constant term is S_t.
        a = [1]
        for child in t:
            b = factor(child)
            c = [0] * (len(a) + len(b) - 1)
            for i, x in enumerate(a):
                for j, y in enumerate(b):
                    c[i+j] += x*y
            a = [x % P for x in c]
        # B_t(z) = z*a(z), and L(z^j) = p_j.
        s = sum(x*p[j] for j, x in enumerate(a, 1)) % P
        return (s,) + tuple(-x % P for x in a)

    # Independent edge inclusion-exclusion check on all nine rooted types.
    for g in free5:
        edges = list(g.edges())
        total = 0
        for mask in range(1 << len(edges)):
            h = nx.Graph()
            h.add_nodes_from(g)
            h.add_edges_from(e for i, e in enumerate(edges) if mask >> i & 1)
            total += (-1)**mask.bit_count() * prod(p[len(c)] for c in nx.connected_components(h))
        assert all(factor(rooted(g, r))[0] == total % P for r in g)
    return factor

values = {}
for q in (3, 243):
    f = evaluator(q)
    rows = [(f(e)[0], f(o)[0]) for _, (e, o) in inventory]
    values[q] = rows
    ties = [inventory[i][0] for i, (a, b) in enumerate(rows) if a == b]
    delta = 1
    for a, b in rows:
        delta = delta * (a-b)**2 % P
    print("order=169 q=", q, "pairs=", len(rows), "parity ties=", len(ties),
          "product of squared parity differences=", delta,
          "distinct among all 1890 values=", len({v for row in rows for v in row}))
    print("first matching, (even,odd)=", inventory[0][0], rows[0], "tied matchings=", ties[:10])
    assert all(f(a)[0] == f(b)[0] for a, b in reroot)
    a, b = [f(t)[0] for t in cut_trees]
    print("order=297 q=", q, "(even,odd)=", (a,b), "even-odd=", (a-b) % P)
    f.cache_clear()

print("order=169 distinct two-point signatures=",
      len(set(zip((v for row in values[3] for v in row),
                  (v for row in values[243] for v in row)))))
```
