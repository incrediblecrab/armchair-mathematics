```python
from collections import Counter
from itertools import product
import networkx as nx

q, inf = 19, 19
X = range(1, q)
recip = [0] + [pow(x, -1, q) for x in X]

# Independently enumerate by normalizing c=1, or d=1 when c=0.
def matrices():
    for a, b in product(X, range(q)):
        yield a, b, 0, 1
    for a, b, d in product(range(q), repeat=3):
        if (a*d - b) % q:
            yield a, b, 1, d

def contract(M):
    a, b, c, d = M
    f = [((a*x+b)*recip[(c*x+d) % q] % q if (c*x+d) % q else inf)
         for x in range(q)]
    f.append(a*recip[c] % q if c else inf)
    image = [0]*18
    seen = set()
    for start in range(20):
        if start in seen:
            continue
        x, cycle = start, []
        while x not in seen:
            seen.add(x)
            if x not in (0, inf):
                cycle.append(x)
            x = f[x]
        assert x == start
        for i, x in enumerate(cycle):
            image[x-1] = cycle[(i+1) % len(cycle)]
    assert sorted(image) == list(X)
    return tuple(image)

def inverse(p):
    return tuple(p.index(x)+1 for x in X)

pool = {contract(M) for M in matrices()}
good = {p for p in pool if all(p[p[x-1]-1] != x for x in X)}
reps = sorted(p for p in good if p < inverse(p))
assert (len(pool), len(good), len(reps)) == (6840, 3076, 1538)
assert all(inverse(p) in good for p in reps)

def mask(p):
    return sum(1 << (18*i+y-1) for i, y in enumerate(p))

masks = [(mask(p), mask(inverse(p))) for p in reps]
G = nx.Graph()
G.add_nodes_from(range(len(reps)))
for i, (a, ai) in enumerate(masks):
    for j in range(i):
        b, bi = masks[j]
        if ((a & b).bit_count() == (a & bi).bit_count() ==
            (ai & b).bit_count() == (ai & bi).bit_count() == 1):
            G.add_edge(i, j)
print("unrestricted inverse-pair graph: vertices, edges, min/max degree:",
      len(G), G.number_of_edges(), min(dict(G.degree).values()), max(dict(G.degree).values()))

# A 136-clique containing v needs all 136 distinct centered paths at 1
# among v and its neighbors. Do not prescribe either a seed or any symmetry.
paths = [tuple(sorted((p[0], inverse(p)[0]))) for p in reps]
coverage = [len({paths[v]} | {paths[u] for u in G[v]}) for v in G]
print("closed-neighborhood path counts at center 1: min, max, number reaching 136:",
      min(coverage), max(coverage), coverage.count(136))

# Reproducible upper certificate on the whole pool: every clique uses
# distinct colors. Break degree ties by lexicographic inverse-pair representative.
colors = {}
for v in sorted(G, key=lambda v: (-G.degree[v], v)):
    forbidden = {colors[u] for u in G[v] if u in colors}
    c = 0
    while c in forbidden:
        c += 1
    colors[v] = c
assert len(colors) == len(G) and all(colors[i] != colors[j] for i, j in G.edges)
print("verified proper coloring: number of colors, class sizes in color order:",
      len(set(colors.values())), sorted(Counter(colors.values()).items()))

s = tuple(2*x % q for x in X)
seed = reps.index(min(s, inverse(s)))
H = G.subgraph(G[seed])
best = max(nx.find_cliques(H), key=len, default=[])
print("seed neighbors, edges among them, exact max seeded inverse pairs without symmetry:",
      len(H), H.number_of_edges(), 1+len(best))
```
