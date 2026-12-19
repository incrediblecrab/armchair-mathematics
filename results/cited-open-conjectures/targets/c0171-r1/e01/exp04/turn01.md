```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
import networkx as nx
import sympy as S

@lru_cache(None)
def edge_sums(hist):
    R = sum(c / S.sqrt(a*b) for (a, b), c in hist)
    Q = sum(c * (1/S.sqrt(a) - 1/S.sqrt(b))**2 for (a, b), c in hist)
    return S.expand(R), S.expand(Q)

def certificate(ncore, edges, lengths, core_tree):
    G, T = nx.Graph(), nx.Graph()
    G.add_nodes_from(range(ncore))
    T.add_nodes_from(range(ncore))
    nxt = ncore
    for (a, b), length in zip(edges, lengths, strict=True):
        path = [a, *range(nxt, nxt + length - 1), b]
        nxt += length - 1
        segment = list(zip(path, path[1:]))
        G.add_edges_from(segment)
        T.add_edges_from(segment if (a, b) in core_tree else segment[:-1])
    assert set(T) == set(G) and nx.is_tree(T)
    ell = sum(d == 1 for _, d in T.degree())
    hist = Counter(tuple(sorted((G.degree[a], G.degree[b]))) for a, b in G.edges())
    R, Q = edge_sums(tuple(sorted(hist.items())))
    assert S.expand(nxt - 2*R - Q) == 0
    return ell, Q

for q, choices in [(4, (1, 2, 3)), (5, (1, 2))]:
    edges = list(combinations(range(q), 2))
    coefficient = S.expand((1 - S.sqrt(S.Rational(2, q-1)))**2)
    margins, count = set(), 0
    for lengths in product(choices, repeat=len(edges)):
        cut = [e for e, d in zip(edges, lengths) if d > 1]
        s = len(cut)
        center = min(range(q), key=lambda x: sum(x in e for e in cut))
        ell, Q = certificate(q, edges, lengths, {e for e in edges if center in e})
        assert ell >= q-1 and q*ell >= (q-2)*s
        assert S.expand(Q - s*coefficient) == 0
        margins.add(S.expand(ell - 2 - Q))
        count += 1
    print(f"K_{q}: {count} length vectors; minimum constructed-tree ell-2-Q = {min(margins)}")
    assert min(margins) >= 0

# Universal clique coefficient comparison, with t=sqrt(2/(q-1)).
t = S.symbols("t", positive=True)
q_of_t = 1 + 2/t**2
gap = S.factor((1 - 2/q_of_t)*(1-t**2) - (1-t)**2)
print("Clique coefficient gap for 0<t<1:", gap)

u, v = 1/S.sqrt(2), 1/S.sqrt(3)
for k in (10, 11, 20):
    w = 1/S.sqrt(k)
    bound = S.expand(2*k*(3*(u-v)**2 + (u-w)**2))
    margins = set()
    for alternating in (False, True):
        group = [i % 2 if alternating else int(i >= k) for i in range(2*k)]
        rim = [(i, (i+1) % (2*k)) for i in range(2*k)]
        spokes = [(2*k+group[i], i) for i in range(2*k)]
        bridge = next((a,b) for a,b in rim if group[a] != group[b])
        tree = set(spokes + [bridge])
        vectors = [[r]*(2*k) + [h]*(2*k) for r,h in product((1,2), repeat=2)]
        vectors.append([1 + i % 4 for i in range(4*k)])
        for lengths in vectors:
            ell, Q = certificate(2*k+2, rim+spokes, lengths, tree)
            assert ell >= 2*k-2 and S.expand(bound-Q) >= 0
            margins.add(S.expand(ell-2-Q))
    print(f"Two hubs, k={k}: minimum ell-2-Q over 10 constructions = {min(margins)}")
    assert min(margins) > 0

# For every k>=10, 0<w<=v<u. Direct spokes cost no more than split spokes.
w = S.symbols("w", nonnegative=True)
assert S.expand((u-v)**2 + (u-w)**2 - (v-w)**2 - 2*(u-v)*(u-w)) == 0
cap = S.expand(3*(u-v)**2 + u**2)
print("Universal rim upper bound on Q/(2k):", cap, "< 3/5:", cap < S.Rational(3,5))
```
