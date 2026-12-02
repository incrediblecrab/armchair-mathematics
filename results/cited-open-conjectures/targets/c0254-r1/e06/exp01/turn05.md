```python
from itertools import combinations, combinations_with_replacement, product
from math import comb
import networkx as nx

def parse(s):
    assert len(s) == 56
    g = nx.Graph()
    g.add_edges_from((ord(a)-65, ord(b)-65) for a, b in zip(s[::2], s[1::2]))
    assert set(g) == set(range(19)) and nx.is_connected(g)
    assert all(g.degree(v) == 3-(v == 18) for v in g)
    return g

def tester(g):
    n = len(g)
    adj = [sum(1 << v for v in g[u]) for u in range(n)]
    def valid(m):
        for u, a in enumerate(adj):
            black = (m >> u) & 1
            if (a & (m if black else ~m)).bit_count() + (black and u == n-1) > 1:
                return False
        return True
    return valid

def masks(n, same, weight):
    k = (n+weight)//2 - same
    for b in combinations(range(n-1), k):
        yield sum(1 << u for u in b) | (same << (n-1))

L = nx.complete_bipartite_graph(3, 3)
L.remove_edge(0, 3)
L.add_edges_from([(0, 6), (3, 6)])
R = nx.disjoint_union(L, L)
R.add_edges_from([(6, 14), (13, 14)])
arms, witnesses = [L, R], []
for g, bins in [(L, [(0, -1)]), (R, [(0, 1), (1, -1)])]:
    valid = tester(g)
    witnesses.append({key: next(m for m in masks(len(g), *key) if valid(m))
                      for key in bins})

rare = [
    ("ADAMAOBCBNBPCDCODPEMENESFGFHFSGHGLHIIKIQJKJLJQKRLRMNOPQR", 172917, 435013),
    ("ADAEAGBCBDBECFCGDFEFGSHOHPHSIJIOIRJKJPKLKMLNLQMNMQNROPQR", 108003, 369955),
    ("ADAEAGBCBDBECFCGDFEFGPHJHLHOIKILIMJKJMKNLNMNOQORPQPRQSRS", 205795, 320284),
]
for s, mo, ms in rare:
    g = parse(s)
    valid = tester(g)
    tested = found = 0
    for m in masks(19, 0, -1):
        tested += 1
        found += valid(m)
    assert tested == comb(18, 9) and found == 0
    d = {(0, 1): mo, (1, -1): ms}
    for (same, weight), m in d.items():
        assert m >> 18 == same and 2*m.bit_count()-19 == weight and valid(m)
    arms.append(g)
    witnesses.append(d)
    print("O(-1):", found, "of", tested, "; O(+1), S(-1) witnesses:", hex(mo), hex(ms))

# Test the known L and R representatives and all three exceptions, with repetition.
# Check assembled witnesses by connected components, not the local-degree predicate.
targets = {}
triples = 0
for ids in combinations_with_replacement(range(len(arms)), 3):
    h = nx.Graph()
    h.add_node(0)
    offsets = []
    for i in ids:
        off = len(h)
        offsets.append(off)
        h.add_edges_from((off+u, off+v) for u, v in arms[i].edges())
        h.add_edge(0, off+len(arms[i])-1)
    assert nx.is_connected(h) and all(d == 3 for _, d in h.degree())
    ds = set()
    for bins in product(*(witnesses[i] for i in ids)):
        if sum(same for same, w in bins) > 1:
            continue
        D = 1 + sum(w for same, w in bins)
        if abs(D) > 2:
            continue
        m = 1 | sum(witnesses[i][b] << off for i, b, off in zip(ids, bins, offsets))
        assert D == 2*m.bit_count()-len(h)
        for c in (0, 1):
            induced = h.subgraph([u for u in h if (m >> u) & 1 == c])
            assert all(len(cc) <= 2 for cc in nx.connected_components(induced))
        ds.add(D)
    k = sum(i != 0 for i in ids)
    assert ds and targets.setdefault(k, ds) == ds
    triples += 1
print("explicit representative triples:", triples)
print("guaranteed target weights by number of R arms:",
      {k: sorted(ds) for k, ds in sorted(targets.items())})
n = 968413 + 83134 + 7618
print("order-19 arms:", n, "; contain L:", n-3, "; missing L but contain R:", 3)
print("unordered order-19 arm triples covered, with repetition:", comb(n+2, 3))
```
