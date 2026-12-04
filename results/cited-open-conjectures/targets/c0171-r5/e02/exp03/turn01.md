```python
from collections import Counter
import networkx as nx
import sympy as S

Ls = (4, 8, 12, 16, 24, 32)
As = (S.Rational(1, 16), S.Rational(1, 6), S.Rational(1, 5), S.Integer(1))

def edge_sum(G):
    d = dict(G.degree())
    hist = Counter(d[u] * d[v] for u, v in G.edges())
    return hist, sum(count / S.sqrt(product) for product, count in hist.items())

def distances(G, reps):
    # Rotations and permutations of pages at each position make one orbit per type.
    return [nx.single_source_shortest_path_length(G, v) for v in reps]

for a in As:
    signs = []
    for L in Ls:
        s = int(S.ceiling(a * L**2))
        # Hubs i, leaves L+i, pages (2+j)*L+i, with positions modulo L.
        G = nx.Graph()
        G.add_edges_from(((2+j)*L+i, (i+b) % L)
                         for i in range(L) for j in range(s) for b in (-1, 0, 1))
        core_hist, core_R = edge_sum(G)
        core_ecc = tuple(max(d.values()) for d in distances(G, (0, 2*L)))

        G.add_edges_from((i, L+i) for i in range(L))
        hist, R = edge_sum(G)
        dh, dp, dl = distances(G, (0, 2*L, L))
        ecc = tuple(max(d.values()) for d in (dh, dp, dl))
        r = min(ecc)
        delta = max(d for _, d in G.degree())
        c = G.number_of_edges() - G.number_of_nodes() + 1
        cost = S.simplify(R - core_R)
        gap = S.simplify(R - r)
        signs.append(int(S.sign(cost - 1)))

        assert hist == {3*(3*s+1): 3*s*L, 3*s+1: L}
        assert core_hist == {9*s: 3*s*L}
        assert (delta, c) == (3*s+1, (2*s-1)*L+1)
        assert S.simplify(core_R - L*S.sqrt(s)) == 0
        assert dh[2*L+L//2] == dp[L//2] == L//2+1
        assert core_ecc == (L//2+1,)*2
        assert ecc == (L//2+1, L//2+2, L//2+2)
        assert S.sign(gap) == 1

        if L == 4 and a == 1:
            print("Example:", dict(L=L, s=s, degree_products=dict(hist),
                  ecc_hub_page_leaf=ecc, core_ecc=core_ecc, R=R,
                  radius=r, gap=gap, stripping_cost=cost))
    print("a =", a, "| L =", Ls, "| signs of (stripping cost - 1) =", signs)

print("All", len(Ls)*len(As), "parameter pairs passed the exact checks.")
```
