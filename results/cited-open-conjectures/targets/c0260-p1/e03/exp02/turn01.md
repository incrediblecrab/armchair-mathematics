```python
from collections import Counter
from itertools import combinations
import networkx as nx

def edge(u, v):
    return (min(u, v), max(u, v))

# Outer vertices 0..4, inner vertices 5..9; block i has offset 10*i.
B = {edge(i, (i+1) % 5) for i in range(5)} - {(0, 1)}
B |= {(i, i+5) for i in range(5)}
B |= {edge(5+i, 5+(i+2) % 5) for i in range(5)}

# Exhaust every local restriction of a spanning 2-factor. A used join
# supplies one unit of degree at its port. Record the path length in edges.
states = Counter()
for left in (0, 1):
    for right in (0, 1):
        degrees = [2-left, 2-right] + [2]*8
        if sum(degrees) % 2:
            continue
        for F in combinations(sorted(B), sum(degrees)//2):
            H = nx.Graph()
            H.add_nodes_from(range(10))
            H.add_edges_from(F)
            if [H.degree(v) for v in range(10)] != degrees:
                continue
            cycles, path = [], None
            for U in nx.connected_components(H):
                if left and 0 in U:
                    assert 1 in U
                    path = len(U)-1
                else:
                    assert all(H.degree(v) == 2 for v in U)
                    cycles.append(len(U))
            states[left, right, path, tuple(sorted(cycles))] += 1
print("Local (left join, right join, through-path edges, cycle lengths): count")
for key, count in sorted(states.items()):
    print(key, count)

def ring(t):
    G = nx.Graph()
    for i in range(t):
        a = 10*i
        G.add_edges_from((a+u, a+v) for u, v in B)
        G.add_edge(a+1, 10*((i+1) % t))
    assert nx.is_connected(G) and all(d == 3 for _, d in G.degree())
    return G

def certificate(t):
    colors = {}
    for i in range(t):
        a = 10*i
        outer = [a, a+4, a+3, a+2, a+1, 10*((i+1) % t)]
        for j, (u, v) in enumerate(zip(outer, outer[1:])):
            colors[edge(u, v)] = (5*i+j) % 2
        inner = [a+6, a+9, a+7, a+5, a+8]
        for j, (u, v) in enumerate(zip(inner, inner[1:])):
            colors[edge(u, v)] = j % 2
        spokes = (2, 2, 3, 4, 5) if i % 2 == 0 else (3, 3, 2, 4, 5)
        for j, c in enumerate(spokes):
            colors[a+j, a+5+j] = c
        colors[a+6, a+8] = spokes[2]
    return colors

def verify(G, colors):
    E = {edge(u, v) for u, v in G.edges()}
    assert set(colors) == E
    sizes = []
    for c in range(6):
        F = {e for e in E if colors[e] == c}
        U = {v for e in F for v in e}
        assert len(U) == 2*len(F)
        if c >= 2:
            assert {e for e in E if e[0] in U and e[1] in U} == F
        sizes.append(len(F))
    assert sum(sizes) == len(E)
    return sizes

base = ring(2)
base_colors = certificate(2)
print("t=2 colors in lexicographic endpoint-pair order:",
      "".join(str(base_colors[e]) for e in sorted(base_colors)))

# The parity projection onto the two-block ring should be locally bijective,
# and the entire certificate should be the pullback of its base coloring.
def project(v):
    return v % 20

for t in (2, 4, 6, 8, 32, 128):
    G, colors = ring(t), certificate(t)
    sizes = verify(G, colors)
    assert all(sorted(project(w) for w in G[v]) == sorted(base[project(v)])
               for v in G)
    assert all(c == base_colors[edge(project(u), project(v))]
               for (u, v), c in colors.items())
    print(f"t={t}: n={len(G)}, covered={sum(sizes)}, class sizes={sizes}")

# Independent small-ring cross-check: enumerate every perfect matching
# and count odd components of its complement.
def matchings(G, free):
    if not free:
        yield ()
        return
    u = min(free)
    for v in G[u]:
        if v in free:
            for tail in matchings(G, free - {u, v}):
                yield ((u, v),) + tail

for t in (2, 4):
    G = ring(t)
    histogram = Counter()
    for M in matchings(G, set(G)):
        F = G.copy()
        F.remove_edges_from(M)
        histogram[sum(len(U) % 2 for U in nx.connected_components(F))] += 1
    print(f"t={t}: odd cycles -> number of spanning 2-factors:",
          dict(sorted(histogram.items())))
```
