```python
from functools import cache
from itertools import accumulate, pairwise
import networkx as nx

# Tile: K4 with opposite edges replaced by paths 0-4-5-1 and
# 2-6-...-(7+d)-3. Only ports 4 and 5 have intertile edges.
def tile(d):
    G = nx.Graph()
    G.add_nodes_from(range(8 + d))
    G.add_edges_from((u, v) for u in (0, 1) for v in (2, 3))
    nx.add_path(G, [0, 4, 5, 1])
    nx.add_path(G, [2, *range(6, 8 + d), 3])
    return G

def mask(s):
    return sum(1 << (int(c) - 1) for c in s)

def digits(m):
    return ''.join(str(i + 1) for i in range(8) if m >> i & 1)

triples = [m for m in range(256) if m.bit_count() == 3]
neighbors = {m: [s for s in triples if not m & s] for m in triples}

@cache
def walks(a, b, length):
    if length == 0:
        return int(a == b)
    return sum(walks(s, b, length - 1) for s in neighbors[a])

for length in (4, 7):
    a = mask("123")
    counts = [min(walks(a, b, length) for b in triples if (a & b).bit_count() == k)
              for k in range(4)]
    print("path length", length, "extension counts by endpoint overlap 0,1,2,3:", counts)
    assert min(counts) > 0  # Palette permutations allow any starting triple.

templates = {}
for d in (0, 1, 4):
    T = tile(d)
    edges = [(1 << u) | (1 << v) for u, v in T.edges]
    independent = [s for s in range(1 << len(T)) if all(s & e != e for e in edges)]
    alpha = max(s.bit_count() for s in independent)
    maxima = [s for s in independent if s.bit_count() == alpha]
    avoid = [s for s in maxima if not s & ((1 << 4) | (1 << 5))]
    covered = [v for v in T if any(s >> v & 1 for s in maxima)]

    colors = list(map(mask, ("123", "124", "567", "568", "456", "378")))
    a, b = colors[2], colors[3]
    for remaining in range(2 + d, 0, -1):
        a = next(s for s in neighbors[a] if walks(s, b, remaining))
        colors.append(a)
    assert len(colors) == len(T) and all(not colors[u] & colors[v] for u, v in T.edges)
    templates[d] = colors
    print("tile d =", d, "alpha =", alpha, "#maximum sets =", len(maxima),
          "vertices in some maximum set =", covered,
          "port-avoiding maximum set =", next(([v for v in T if s >> v & 1] for s in avoid), None),
          "color triples in vertex order =", list(map(digits, colors)))

# Independent whole-graph check, including each boosted edge separately.
for t in (2, 3):
    for d in (1, 4):
        ds = [d] + [0] * (t - 1)
        tiles = [tile(h) for h in ds]
        starts = list(accumulate(map(len, tiles), initial=0))[:-1]
        G = nx.disjoint_union_all(tiles)
        G.add_edges_from((starts[i] + 5, starts[(i + 1) % t] + 4) for i in range(t))
        colors = [c for h in ds for c in templates[h]]
        assert nx.check_planarity(G)[0] and max(dict(G.degree()).values()) == 3
        assert not any(nx.triangles(G).values())
        assert all(not colors[u] & colors[v] for u, v in G.edges)
        sets = list(map(frozenset, nx.find_cliques(nx.complement(G))))
        alpha = max(map(len, sets))
        covered = set().union(*(I for I in sets if len(I) == alpha))
        deficits = {3 * (len(G) + 2) - 8 * max(len(I) + int(u in I or v in I) for I in sets)
                    for u, v in G.edges}
        print("t,d =", (t, d), "n,alpha =", (len(G), alpha), "8alpha-3n =", 8*alpha-3*len(G),
              "edges missed by every maximum set =", sum(u not in covered and v not in covered for u,v in G.edges),
              "distinct doubled-edge 3W-8A =", sorted(deficits))
```
