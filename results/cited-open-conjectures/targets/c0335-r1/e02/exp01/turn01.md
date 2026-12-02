```python
from collections import Counter
from fractions import Fraction
from itertools import combinations
import networkx as nx
import numpy as np

def breadth_first(degrees):
    g = nx.empty_graph(len(degrees))
    nxt = 1
    for v, d in enumerate(degrees):
        children = d - int(v != 0)
        g.add_edges_from((v, w) for w in range(nxt, nxt + children))
        nxt += children
    assert nxt == len(degrees) and nx.is_tree(g)
    assert [g.degree(v) for v in range(nxt)] == degrees
    return g

S = breadth_first([4]*24 + [3, 2] + [1]*51)
C = breadth_first([4]*25 + [1]*52)

def shape(g):
    # Every swap preserves labeled degrees. Any isomorphism must fix
    # vertex 25, the unique degree-two vertex, so a rooted code is exact.
    def code(v, parent):
        return tuple(sorted(code(w, v) for w in g[v] if w != parent))
    return code(25, None)

ds = dict(nx.all_pairs_shortest_path_length(S))
edges = sorted(tuple(sorted(e)) for e in S.edges)
ids = {shape(S): 0}
graphs, moves, multiplicity = [S], [None], Counter()
adjacent = 0
for e, f in combinations(edges, 2):
    # The nearest endpoints are precisely those in the middle component.
    _, a, b = min((ds[x][y], x, y) for x in e for y in f)
    u, v = sum(e) - a, sum(f) - b
    adjacent += (a == b)
    added = ((b, u), (a, v))
    t = S.copy()
    t.remove_edges_from((e, f))
    t.add_edges_from(added)
    assert nx.is_tree(t) and all(t.degree(i) == S.degree(i) for i in S)
    key = shape(t)
    if key not in ids:
        ids[key] = len(graphs)
        graphs.append(t)
        moves.append(((e, f), added))
    multiplicity[ids[key]] += 1

assert sum(multiplicity.values()) == 2850
print("pairs, adjacent pairs, unrooted classes, pairs yielding S:",
      2850, adjacent, len(graphs), multiplicity[0])

K = 32
def bounds(g):
    ds = dict(nx.all_pairs_shortest_path_length(g))
    D = np.array([[ds[i][j] for j in range(77)] for i in range(77)], dtype=object)
    x = np.ones(77, dtype=object)
    out = []
    for k in range(K + 1):
        y = D @ x
        ratios = [Fraction(a, b) for a, b in zip(y, x)]
        out.append((min(ratios), max(ratios)))
        x = y
    return out

B = {i: bounds(g) for i, g in enumerate(graphs)}
B["C"] = bounds(C)
nonS = list(range(1, len(graphs)))

def enclosure(lo, hi, places=10):
    s = 10**places
    def fmt(z):
        sign = "-" if z < 0 else ""
        q, r = divmod(abs(z), s)
        return f"{sign}{q}.{r:0{places}d}"
    return (fmt((lo*s)//1), fmt(-((-hi*s)//1)))

def gap(i, j):
    return enclosure(B[i][K][0] - B[j][K][1], B[i][K][1] - B[j][K][0])

def certify_below(i, rivals):
    if not rivals:
        return
    for k in range(K + 1):
        j = min(rivals, key=lambda t: B[t][k][0])
        u, l = B[i][k][1], B[j][k][0]
        if u < l:
            print("uniform certificate: base, #rivals, k, min-L rival, U, min L:",
                  i, len(rivals), k, j, str(u), str(l))
            print("cross-products:", u.numerator*l.denominator, "<",
                  l.numerator*u.denominator)
            return
    print("no uniform strict separation for base", i, "against", len(rivals), "rivals")

print("C, S, S-C enclosures at k=32:",
      enclosure(*B["C"][K]), enclosure(*B[0][K]), gap(0, "C"))
certify_below("C", [0])
for base in ("C", 0):
    rivals = list(range(len(graphs))) if base == "C" else nonS
    higher = [i for i in rivals if B[base][K][1] < B[i][K][0]]
    lower = [i for i in rivals if B[i][K][1] < B[base][K][0]]
    print("base, higher/lower/unresolved classes:",
          base, len(higher), len(lower), len(rivals)-len(higher)-len(lower))
    certify_below(base, higher)
    if lower:
        i = min(lower, key=lambda t: B[t][K][1])
        print("improving class, (deleted, added), gap:", i, moves[i], gap(i, base))
        certify_below(i, [base])

i = min(nonS, key=lambda t: B[t][K][1])
print("lowest-upper-bound non-S class, (deleted, added), multiplicity:", i, moves[i], multiplicity[i])
print("radius, gap over S, gap over C:", enclosure(*B[i][K]), gap(i, 0), gap(i, "C"))
certify_below(i, [j for j in nonS if j != i])
```
