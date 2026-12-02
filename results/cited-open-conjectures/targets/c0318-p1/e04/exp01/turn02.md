```python
from collections import Counter
from functools import cache
from itertools import combinations

n = 11
chords = [(a, b) for a, b in combinations(range(n), 2) if 1 < b-a < n-1]
bit = {d: 1 << k for k, d in enumerate(chords)}
def crosses(x, y):
    a, b = x
    c, d = y
    return a < c < b < d or c < a < d < b

compatible = [sum(1 << j for j, y in enumerate(chords) if not crosses(x, y))
              for x in chords]
def noncrossing(p, need, chosen):
    if not need:
        yield chosen
        return
    while p.bit_count() >= need:
        b = p & -p
        p ^= b
        yield from noncrossing(p & compatible[b.bit_length()-1], need-1, chosen | b)

T = set(noncrossing((1 << len(chords))-1, 8, 0))
assert len(T) == 4862
rot = [bit[tuple(sorted(((a+1) % n, (b+1) % n)))] for a, b in chords]
def rotate(t):
    return sum(rot[k] for k in range(len(chords)) if t & (1 << k))

O = []
seen = set()
for t in sorted(T):
    if t not in seen:
        orbit = [t]
        for _ in range(10):
            orbit.append(rotate(orbit[-1]))
        assert rotate(orbit[-1]) == t and len(set(orbit)) == 11
        assert set(orbit) <= T and not seen.intersection(orbit)
        seen.update(orbit)
        O.append(tuple(orbit))
assert seen == T and len(O) == 442
ear = sum(bit[a, b] for a, b in chords if b-a in (2, 9))
e = [(o[0] & ear).bit_count() for o in O]
assert all(sum(bool(t & bit[1, 10]) for t in o) == k for o, k in zip(O, e))

# Direct threshold clique search on raw chord intersections, with no orbit
# symmetry reduction. Each branch selects the least remaining clique vertex.
def exceeds(vertices, bound):
    adj = [sum(1 << j for j, u in enumerate(vertices) if j != i and t & u)
           for i, t in enumerate(vertices)]
    def clique(p, k):
        if k == 1:
            return bool(p)
        while p.bit_count() >= k:
            b = p & -p
            p ^= b
            if clique(p & adj[b.bit_length()-1], k-1):
                return True
        return False
    return clique((1 << len(vertices))-1, bound+1)

N = len(O)
bad = {i for i in range(N) if exceeds(O[i], e[i])}
assert len(bad) == 218

@cache
def tight_pair(i, j):
    return not exceeds(O[i] + O[j], e[i] + e[j])

free = set(range(N))
pairs = []
partners = []
while free & bad:
    i = min(free & bad)
    js = sorted(free - {i}, key=lambda j: (j not in bad, e[j], j))
    j = next((j for j in js if tight_pair(*sorted((i, j)))), None)
    if j is None:
        break
    pairs.append((i, j))
    partners.append(j)
    free.difference_update((i, j))

print("greedy pairs:", len(pairs), "remaining non-tight singletons:", sorted(free & bad),
      "distinct pair probes:", tight_pair.cache_info().currsize, flush=True)

if free & bad:
    # Certify an integral partition if it exists by matching all orbit indices;
    # if a perfect matching fails, the fractional double-cover proof still stands.
    import networkx as nx
    G = nx.Graph()
    G.add_nodes_from(range(N))
    G.add_edges_from((i, j) for i, j in combinations(range(N), 2)
                     if (i not in bad and j not in bad) or tight_pair(i, j))
    pairs = sorted(tuple(sorted(p)) for p in nx.max_weight_matching(G, maxcardinality=True))
    free = set(range(N)) - {v for p in pairs for v in p}
    print("full graph matching size:", len(pairs), "unmatched:", sorted(free), flush=True)
    print("matching:", pairs, flush=True)
else:
    print("partners of successive least uncovered non-tight singletons:", partners, flush=True)

if not free & bad:
    blocks = pairs + [(i,) for i in sorted(free)]
    assert sorted(i for B in blocks for i in B) == list(range(N))
    counts = Counter()
    total = 0
    for B in blocks:
        vs = sum((O[i] for i in B), ())
        b = sum(e[i] for i in B)
        star = [t for t in vs if t & bit[1, 10]]
        assert len(star) == b and all(x & y for x, y in combinations(star, 2))
        assert not exceeds(vs, b)
        counts[len(B), b] += 1
        total += b
    assert total == 1430
    print("independently verified integral partition; (block arity, exact maximum):",
          sorted(counts.items()))
    print("sum of unrestricted local maxima:", total)
```
