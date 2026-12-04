```python
from collections import Counter, deque
from itertools import combinations

names = """0127a 0257a 1237a 0258a 1367a 0258b 1367b 0568b 1368b
0368b 1568b 0348b 1569b 0348c 1569c 0349c 1459c 3459c""".split()
F = list(map(frozenset, names))
V = sorted(frozenset.union(*F))
assert len(set(F)) == len(F) and {len(f) for f in F} == {5}
print("vertices:", V, "facets:", len(F))

I = set(range(len(F)))
adj = [set() for _ in F]
edges = [(i, j) for i, j in combinations(sorted(I), 2) if len(F[i] & F[j]) == 4]
for i, j in edges:
    adj[i].add(j)
    adj[j].add(i)

def bfs(start, allowed):
    dist = {start: 0}
    queue = deque([start])
    while queue:
        i = queue.popleft()
        for j in adj[i] & allowed:
            if j not in dist:
                dist[j] = dist[i] + 1
                queue.append(j)
    return dist

D = [bfs(i, I) for i in range(len(F))]
print("dual edges (zero-based):", edges)
print("BFS layers from", names[0], ":",
      [[names[j] for j in sorted(I) if D[0].get(j) == k]
       for k in range(max(D[0].values()) + 1)])
print("endpoint distance:", D[0].get(len(F) - 1),
      "diameter:", max(max(row.values()) for row in D) if all(row.keys() == I for row in D) else None)

faces = {frozenset(t) for f in F for k in range(len(f) + 1) for t in combinations(f, k)}
disconnected = []
nonflag = []
vertex_max_cliques = {}
label = lambda s: "".join(sorted(s)) or "empty"

for s in sorted(faces, key=lambda s: (len(s), sorted(s))):
    containing = {i for i in I if s <= F[i]}
    if bfs(min(containing), containing).keys() != containing:
        disconnected.append(label(s))

    link = {t - s for t in faces if s <= t}
    cliques = {frozenset()}
    for x in V:
        if frozenset([x]) not in link:
            continue
        neighbors = {y for y in V if y != x and frozenset([x, y]) in link}
        cliques.update([c | {x} for c in cliques if c <= neighbors])
    assert link <= cliques
    if missing := cliques - link:
        witness = min(missing, key=lambda c: (len(c), sorted(c)))
        nonflag.append((label(s), label(witness)))
    if len(s) == 1:
        vertex_max_cliques[label(s)] = sum(not any(c < e for e in cliques) for c in cliques)

print("faces by cardinality:", sorted(Counter(map(len, faces)).items()))
print("faces with disconnected containing-facet graph:", disconnected)
print("all nonflag links (face, smallest missing clique):", nonflag)
print("vertex-link maximal-clique counts:", [vertex_max_cliques[v] for v in V])
m = frozenset("013")
print("013 absent:", m not in faces, "facets witnessing its edges:",
      {label(m - {v}): next((names[i] for i in sorted(I) if m - {v} <= F[i]), None)
       for v in sorted(m)})
```
