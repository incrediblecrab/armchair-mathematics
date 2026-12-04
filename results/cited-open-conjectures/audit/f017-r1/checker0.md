```python
from collections import Counter, deque
from itertools import combinations

construction = """
0127a | 0257a 1237a | 0258a 1367a | 0258b 1367b | 0568b 1368b |
0368b 1568b | 0348b 1569b | 0348c 1569c | 0349c 1459c | 3459c
"""


def distances(graph, start, allowed):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        f = queue.popleft()
        for g in graph[f] & allowed:
            if g not in dist:
                dist[g] = dist[f] + 1
                queue.append(g)
    return dist


def nonflag_witness(link):
    vertices = sorted(next(iter(t)) for t in link if len(t) == 1)
    for size in range(3, len(vertices) + 1):
        for items in combinations(vertices, size):
            m = frozenset(items)
            # In a downward-closed link, checking immediate subsets suffices.
            if m not in link and all((m - {v}) in link for v in m):
                return m
    return None


generators = [
    frozenset(int(ch, 16) for ch in token)
    for token in construction.replace("|", " ").split()
]
faces = {
    frozenset(items)
    for f in generators
    for size in range(len(f) + 1)
    for items in combinations(f, size)
}
empty = frozenset()
vertices = frozenset(next(iter(s)) for s in faces if len(s) == 1)
closed = empty in faces and all((s - {v}) in faces for s in faces for v in s)
facets = {
    s for s in faces if not any((s | {v}) in faces for v in vertices - s)
}
sizes = sorted({len(f) for f in facets})
n, d = len(vertices), max(sizes)
pure = len(sizes) == 1
print("Vertices:", sorted(vertices), "n =", n)
print("Face counts by cardinality:", dict(sorted(Counter(map(len, faces)).items())))
print("Downward closed:", closed, "maximal faces match input:", facets == set(generators))
print("Facet sizes:", sizes, "pure:", pure, "d =", d, "dimension =", d - 1)

dual = {f: {g for g in facets if f != g and len(f & g) == d - 1} for f in facets}
disconnected = []
nonflag = {}
for s in sorted(faces, key=lambda t: (len(t), sorted(t))):
    containing = {f for f in facets if s <= f}
    reached = distances(dual, next(iter(containing)), containing)
    if len(reached) != len(containing):
        disconnected.append(s)

    link = {t - s for t in faces if s <= t}
    witness = nonflag_witness(link)
    if witness is not None:
        nonflag[s] = witness

fd = 1 + max(map(len, nonflag), default=-1)
print("Normal:", not disconnected, "faces with disconnected facet subgraphs:",
      [sorted(s) for s in disconnected])
print("Nonflag links (face, minimal nonface in its link):",
      [(sorted(s), sorted(m)) for s, m in nonflag.items()])
print("Complex flag:", empty not in nonflag,
      "all vertex links flag:", all(len(s) != 1 for s in nonflag), "fd =", fd)

diameter = None
if empty not in disconnected:
    diameter, first, last = max(
        (distance, tuple(sorted(f)), tuple(sorted(g)))
        for f in facets
        for g, distance in distances(dual, f, facets).items()
    )
    print("Dual diameter:", diameter, "attained by:", first, last)
else:
    print("Dual graph disconnected; no finite diameter.")
print("Hirsch bound n - d =", n - d)

refutes = (closed and vertices == frozenset(range(13)) and pure and d == 5
           and not disconnected and fd == 1 and diameter is not None
           and diameter > n - d)
print("VERDICT: REFUTES" if refutes else "VERDICT: DOES-NOT-REFUTE")
```
