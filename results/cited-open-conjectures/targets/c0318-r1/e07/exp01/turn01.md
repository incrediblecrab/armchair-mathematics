```python
from functools import cache
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
from tempfile import NamedTemporaryFile
import json

n, target = 11, 297
reps = [(0, 2, 4), (0, 2, 5), (0, 2, 6), (0, 3, 6), (0, 3, 7)]
chords = [(a, b) for a, b in combinations(range(n), 2) if 1 < b-a < n-1]
bit = {e: 1 << i for i, e in enumerate(chords)}

@cache
def triangulate(a, b):
    if b-a < 2:
        return (0,)
    return tuple(
        x | y | bit.get((a, k), 0) | bit.get((k, b), 0)
        for k in range(a+1, b)
        for x in triangulate(a, k)
        for y in triangulate(k, b)
    )

masks = sorted(triangulate(0, n-1))
fans = [sum(b for e, b in bit.items() if v in e) for v in range(n)]
assert all(f in masks for f in fans)

def gaps(t):
    a, b, c = t
    return tuple(sorted((b-a, c-b, n+a-c)))

assert len(set(map(gaps, reps))) == 5
assert set(map(gaps, reps)) == {
    gaps(t) for t in combinations(range(n), 3) if min(gaps(t)) >= 2
}

records = []
for apices in reps:
    pool = [m for m in masks if all(m & fans[v] for v in apices)]
    used, edges = set(), []
    for i, x in enumerate(pool):
        if x in used:
            continue
        for j in range(i+1, len(pool)):
            y = pool[j]
            if y not in used and (x & y) == 0:
                edges.append((x, y))
                used.update((x, y))
                break
    greedy = len(edges)
    if greedy < target:
        import networkx as nx
        graph = nx.Graph()
        graph.add_nodes_from(pool)
        graph.add_edges_from((x, y) for x, y in combinations(pool, 2) if not (x & y))
        edges = sorted(tuple(sorted(e)) for e in
                       nx.max_weight_matching(graph, maxcardinality=True))
    records.append(dict(apices=apices, survivors=len(pool), greedy=greedy,
                        pairs=edges[:target], extra_pairs=edges[target:]))

cert = dict(n=n, chords=chords, records=records)
with NamedTemporaryFile(prefix="kalai11-fan-triples-", suffix=".json", delete=False) as f:
    f.write(json.dumps(cert, sort_keys=True, separators=(",", ":")).encode("ascii"))
    path = Path(f.name)

raw = path.read_bytes()
saved = json.loads(raw)
assert saved["n"] == n and list(map(tuple, saved["chords"])) == chords
assert [tuple(r["apices"]) for r in saved["records"]] == reps

# Independently validate the universe geometrically; the Catalan count proves completeness.
geom = {m: frozenset(e for i, e in enumerate(chords) if (m >> i) & 1) for m in masks}
assert len(masks) == len(geom) == comb(18, 9)//10 == 4862
for t in geom.values():
    assert len(t) == 8
    assert not any(a < c < b < d or c < a < d < b
                   for (a, b), (c, d) in combinations(t, 2))

print("apices | survivors | greedy pairs | saved target pairs | all replayed pairs | upper bound")
for r in saved["records"]:
    apices = r["apices"]
    survivors = {m for m, t in geom.items()
                 if all(any(v in e for e in t) for v in apices)}
    assert len(survivors) == r["survivors"] == 1727
    seen = set()
    edges = r["pairs"] + r["extra_pairs"]
    for x, y in edges:
        assert x in survivors and y in survivors
        assert x != y and x not in seen and y not in seen
        assert (x & y) == 0 and geom[x].isdisjoint(geom[y])
        seen.update((x, y))
    assert len(seen) == 2*len(edges)
    assert len(r["pairs"]) == min(target, len(edges))
    print(tuple(apices), len(survivors), r["greedy"], len(r["pairs"]),
          len(edges), len(survivors)-len(edges), sep=" | ")
print("hypothesis verified:", all(len(r["pairs"]) == target for r in saved["records"]))
print("certificate:", path)
print("SHA-256:", sha256(raw).hexdigest())
```
