```python
from itertools import combinations, product

L = range(6)
pairs = list(combinations(L, 2))
path = {(a, a + 1) for a in range(5)}

def consecutive(i, j):
    return (i - j) % 6 in (1, 5)

# Test the same cross-edge implication on 3 x 3 layers. First use a
# cross-edge agreeing in both coordinates, if one exists anywhere.
# Otherwise, copies of one fresh cell in nonconsecutive layers are nonadjacent.
checks = 0
for i, j in pairs:
    if consecutive(i, j):
        continue
    u, v = next((u, v) for u, v in product(L, repeat=2)
                if len({i, j, u, v}) == 4 and consecutive(i, u) and consecutive(j, v)
                and not any(consecutive(a, b) for a, b in [(i, v), (u, j), (u, v)]))
    layers = (i, u, i, j, v, j)
    for kind, y in [('both', (0, 0)), ('row', (0, 1)), ('column', (1, 0))]:
        if kind == 'both':
            cells = [(s, s) for s in (1, 1, 0, 0, 2, 2)]
        else:
            cells = [(2, 2), (2, 2), (0, 0), y, (2, 2), (2, 2)]
        vertices = [(l, *c) for l, c in zip(layers, cells)]
        assert len(set(vertices)) == 6
        forced = {(a, b) for a, b in pairs
                  if consecutive(layers[a], layers[b]) or (a, b) == (2, 3)}
        possible = set(forced)
        for a, b in pairs:
            if not any(x == z for x, z in zip(cells[a], cells[b])):
                continue
            if kind != 'both' and layers[a] != layers[b] and cells[a] == cells[b]:
                continue
            possible.add((a, b))
        assert possible == forced == path
        checks += 1
        if (i, j) == (0, 2):
            print("3x3", kind, vertices)
print("3x3 cases verified:", checks, "exact induced edges:", sorted(path))

# If no lower bound on grid dimensions is intended, test the path
# implication itself on six full 2 x 2 layers with all optional edges.
V = list(product(L, range(2), range(2)))
def edge(x, y):
    return x != y and (consecutive(x[0], y[0]) or x[1] == y[1] or x[2] == y[2])

N = {x: {y for y in V if edge(x, y)} for x in V}
counts = [0] * (len(V) + 1)
def extend(p):
    counts[len(p)] += 1
    for z in N[p[-1]]:
        if z not in p and all(z not in N[x] for x in p[:-1]):
            extend(p + (z,))
for x in V:
    extend((x,))
print("2x2 full mask: vertices, edges, unoriented induced P2 through P6:",
      len(V), sum(map(len, N.values())) // 2, [counts[t] // 2 for t in range(2, 7)])
assert edge((0, 0, 0), (2, 0, 1)) and counts[5] == counts[6] == 0

def shadow(x):
    return (x[0], 1 - x[1], 1 - x[2])
assert all(shadow(x) != x and shadow(x) not in N[x] for x in V)
assert all({shadow(y) for y in N[x]} == N[shadow(x)] for x in V)
D = {(0, 0, 0), (0, 1, 0)}
assert D.union(*(N[x] for x in D)) == set(V)
print("2x2 full mask: c=2; one cop evaded by flipping both coordinates;",
      "dominating cop starts:", sorted(D))
```
