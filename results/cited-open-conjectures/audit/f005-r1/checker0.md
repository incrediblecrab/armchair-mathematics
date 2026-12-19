```python
from collections import deque
from itertools import combinations


def subsets(vertices, min_size=0):
    vertices = sorted(vertices)
    for size in range(min_size, len(vertices) + 1):
        yield from map(frozenset, combinations(vertices, size))


def distances(graph, start, allowed):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        u = queue.popleft()
        for v in graph[u] & allowed:
            if v not in dist:
                dist[v] = dist[u] + 1
                queue.append(v)
    return dist


def flag_obstruction(link):
    vertices = frozenset().union(*link)
    for m in subsets(vertices, min_size=3):
        # By downward closure, checking single deletions checks all proper subsets.
        if m not in link and all((m - {v}) in link for v in m):
            return m
    return None


words = "0127 0257 1237 0258 1367 0568 1368 0368 1568 0348 1569 0349 1459 3459".split()
labels = {
    frozenset(map(int, word)): name
    for name, word in zip("ABCDEFGHIJKLMN", words, strict=True)
}
faces = {s for tetrahedron in labels for s in subsets(tetrahedron)}
vertices = frozenset().union(*faces)
facets = {
    labels[f]: f for f in faces
    if not any((f | {v}) in faces for v in vertices - f)
}
n = len(vertices)
sizes = {len(f) for f in facets.values()}
d = max(sizes)
pure = len(sizes) == 1
print(f"vertices={sorted(vertices)}, n={n}, facets={len(facets)}")
print(f"facet sizes={sorted(sizes)}, pure={pure}, d={d}, dimension={d - 1}")
print("face counts by size starting at 0:",
      [sum(len(f) == k for f in faces) for k in range(d + 1)])

graph = {a: set() for a in facets}
for a, b in combinations(facets, 2):
    if len(facets[a] & facets[b]) == d - 1:
        graph[a].add(b)
        graph[b].add(a)

disconnected_stars = []
obstructions = {}
for sigma in sorted(faces, key=lambda s: (len(s), sorted(s))):
    star = {a for a, f in facets.items() if sigma <= f}
    if len(distances(graph, min(star), star)) != len(star):
        disconnected_stars.append(sorted(sigma))

    link = {f - sigma for f in faces if sigma <= f}
    witness = flag_obstruction(link)
    if witness is not None:
        obstructions[sigma] = witness

normal = not disconnected_stars
fd = 1 + max((len(s) for s in obstructions), default=-1)
print(f"stars checked={len(faces)}, normal={normal}, disconnected stars={disconnected_stars}")
print(f"links checked={len(faces)}, nonflag links={len(obstructions)}, fd={fd}")
for sigma, witness in obstructions.items():
    print(f"link of {sorted(sigma)}: minimal nonface {sorted(witness)}")

nodes = set(facets)
rows = {a: distances(graph, a, nodes) for a in nodes}
diameter = None
if all(len(row) == len(nodes) for row in rows.values()):
    diameter, a, b = max((dist, a, b) for a, row in rows.items() for b, dist in row.items())
    print(f"diameter={diameter}, attained by {a}={sorted(facets[a])} and {b}={sorted(facets[b])}")
else:
    print("diameter undefined: dual graph disconnected")
print(f"Hirsch bound n-d={n - d}")

refutes = pure and d == 4 and normal and fd == 1 and diameter is not None and diameter > n - d
print("VERDICT: REFUTES" if refutes else "VERDICT: DOES-NOT-REFUTE")
```
