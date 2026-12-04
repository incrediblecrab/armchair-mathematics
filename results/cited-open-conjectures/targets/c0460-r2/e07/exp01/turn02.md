```python
from collections import Counter
from itertools import product
from math import isqrt, prod
import networkx as nx

# Rank 257, Delta 161 exactly. Four hubs form a path of bridges.
# At hub i attach k_i petals, each a triangle or square meeting the
# rest only at that hub. Give every nonhub petal vertex one leaf.
ks = (80, 79, 79, 19)
ds = (161, 160, 160, 39)
T = 10**9

def x(d):
    l = isqrt(T*T // d)
    return l, l + (l*l*d != T*T)

def isum(intervals):
    return tuple(map(sum, zip(*intervals))) if intervals else (0, 0)

def vertex(d, cyclic_neighbors, external):
    # I = sum of x over neighbors in the bridgeless component.
    # J = sum over incident bridges, INCLUDING tail edges.
    return d, len(cyclic_neighbors), isum([x(j) for j in cyclic_neighbors]), isum(external)

def dx(d):
    return x(d-1)[0]-x(d)[1], x(d-1)[1]-x(d)[0]

def edge_change(u, v):
    # Certified interval for T^2 * (R(G-uv) - R(G)).
    def end(u, v):
        d, _, I, J = u
        # The occurrence subtracted here was included in I with the
        # identical lower/upper endpoints, so it cancels exactly.
        return tuple(dx(d)[j]*(I[j]-x(v[0])[j]+J[j]) for j in range(2))
    a, b = end(u, v), end(v, u)
    return tuple(a[j]+b[j]-x(u[0])[1-j]*x(v[0])[1-j] for j in range(2))

def component_charge(u):
    # Summing the changes over cyclic edges gives, at each vertex,
    # (x(d-1)-x(d))*((a-1)*I+a*J) - x(d)*I/2.
    # Return bounds scaled by 2*T^2.
    d, a, I, J = u
    return tuple(2*dx(d)[j]*((a-1)*I[j]+a*J[j])-x(d)[1-j]*I[1-j]
                 for j in range(2))

aggregate_counts, pointwise_counts = [], []
for i, (k, d) in enumerate(zip(ks, ds)):
    # Do NOT choose corridor lengths yet. The first bridge neighbor
    # has degree either the adjacent hub's degree or two.
    external = [(x(ds[j])[0], x(2)[1]) for j in (i-1, i+1) if 0 <= j < 4]
    hub = vertex(d, [3]*(2*k), external)
    near = vertex(3, [d, 3], [x(1)])
    opposite = vertex(3, [3, 3], [x(1)])
    spoke = edge_change(hub, near)
    triangle = edge_change(near, near)
    square = edge_change(near, opposite)
    assert spoke[0] > 0 and triangle[1] < 0 and square[0] > 0

    ch, cn, co = map(component_charge, (hub, near, opposite))
    agg, pt = [], []
    for t in range(k+1):  # number of triangles; k-t squares
        lower = ch[0] + 2*k*cn[0] + (k-t)*co[0]
        if lower > 0:
            agg.append(t)
            if spoke[0] > 0 and (not t or triangle[0] > 0) and (t == k or square[0] > 0):
                pt.append(t)
    assert agg == list(range(k+1)) and pt == [0]
    aggregate_counts.append(len(agg))
    pointwise_counts.append(len(pt))
    print("hub", d, "triangle upper / 10^18", triangle[1],
          "square lower / 10^18", square[0],
          "aggregate passes", len(agg), "pointwise passes", pt)

print("petal-count profiles: aggregate survivors", prod(aggregate_counts),
      "pointwise survivors", prod(pointwise_counts))

# Only the all-square profile survived deletion. Realize every reduced
# bridge-length triple and compute every eccentricity by integer BFS.
radii = Counter()
for lengths in product((1, 2, 3), repeat=3):
    G = nx.Graph()
    G.add_nodes_from(range(4))
    pos = [0]
    for L in lengths:
        pos.append(pos[-1]+L)
    coord = {i: (pos[i], 0) for i in range(4)}
    for i, L in enumerate(lengths):
        path = [i]
        for j in range(1, L):
            v = ("bridge", i, j)
            coord[v] = (pos[i]+j, 0)
            path.append(v)
        nx.add_path(G, path+[i+1])
    for i, k in enumerate(ks):
        for j in range(k):
            a, b, c = [(i, j, s) for s in range(3)]
            nx.add_path(G, [i, a, b, c, i])
            for v, depth in ((a, 1), (b, 2), (c, 1)):
                leaf = (*v, "leaf")
                G.add_edge(v, leaf)
                coord[v] = (pos[i], depth)
                coord[leaf] = (pos[i], depth+1)
    assert G.number_of_edges()-len(G)+1 == 257 and max(dict(G.degree()).values()) == 161
    ecc = nx.eccentricity(G)
    assert all(ecc[v] == 3+depth+max(s, pos[-1]-s) for v, (s, depth) in coord.items())
    r = min(ecc.values())
    radii[r] += 1

    # An edge-degree histogram is an exact radical certificate:
    # each entry ((p,q),m) contributes m/sqrt(p*q).
    hist = Counter(tuple(sorted((G.degree(u), G.degree(v)))) for u, v in G.edges())
    expected = Counter({(1, 3): 771, (3, 3): 514})
    for k, d in zip(ks, ds):
        expected[3, d] += 2*k
    for p, q, L in zip(ds, ds[1:], lengths):
        if L == 1:
            expected[tuple(sorted((p, q)))] += 1
        else:
            expected[2, p] += 1
            expected[2, q] += 1
            expected[2, 2] += L-2
    assert hist == expected and hist[3, 3] > 3*(r-1)
    if lengths == (1, 2, 3):
        print("mixed bridges", lengths, "n,m", len(G), G.number_of_edges(),
              "eccentricities", sorted(Counter(ecc.values()).items()),
              "exact R histogram", sorted(hist.items()))
print("all deletion-surviving realizations by radius:", sorted(radii.items()))
```
