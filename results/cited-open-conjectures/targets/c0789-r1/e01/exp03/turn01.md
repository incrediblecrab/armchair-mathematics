```python
from collections import Counter
from itertools import combinations, product
import networkx as nx

p = 17
X = range(18)  # 17 denotes infinity
recip = [0] + [pow(x, -1, p) for x in range(1, p)]

def bases():
    for a, b in product(range(1, p), range(p)):
        yield "affine", [(a*x + b) % p for x in range(p)] + [p]
    for d, u, b in product(range(p), range(p), range(1, p)):
        yield "nonaffine", [
            p if x == d else (u + b*recip[(x-d) % p]) % p
            for x in range(p)
        ] + [u]

T = [bytes([(x+c) % p for x in range(p)] + [p]) for c in range(p)]

def conjugate(g, c):
    return bytes(T[c % p][g[x]] for x in T[-c % p])

def inverse(g):
    h = bytearray(18)
    for x, y in enumerate(g):
        h[y] = x
    return bytes(h)

def agreements(g, h):
    return sum(x == y for x, y in zip(g, h))

ops = [(0, 0), *combinations(X, 2)]  # first operation leaves the map unchanged
raw, eligible, seeds = Counter(), Counter(), {}
for kind, m in bases():
    assert len(set(m)) == 18
    raw[kind] += len(ops)
    for i, j in ops:
        m[i], m[j] = m[j], m[i]
        if all(m[m[x]] != x for x in X):
            eligible[kind] += 1
            if m[p] == 0:
                g = bytes(m)
                assert g not in seeds
                seeds[g] = kind
        m[i], m[j] = m[j], m[i]

normalized = Counter(seeds.values())
assert all(eligible[k] == p*normalized[k] for k in raw)
print("generated:", dict(raw), "cycle-eligible:", dict(eligible),
      "normalized orbits:", dict(normalized))

hist = {k: Counter() for k in raw}
partners, passing = {}, {}
best = None
for g, kind in sorted(seeds.items()):
    h = inverse(g)
    partner = conjugate(h, -h[p])
    assert partner in seeds and partner != g
    partners[g] = partner
    orbit = tuple(conjugate(g, c) for c in range(p))
    assert len(set(orbit)) == p and h not in orbit
    counts = tuple(agreements(g, f) for f in orbit[1:])
    assert counts == counts[::-1]
    score = counts.count(1)
    hist[kind][score] += 1
    if best is None or score > best[0]:
        best = score, tuple(g), counts
    if score == p-1:
        passing[g] = orbit

assert all(partners[h] == g for g, h in partners.items())
print("number of nonidentity shifts with exactly one agreement -> orbit count:",
      {k: dict(sorted(v.items())) for k, v in hist.items()})
print("best (score out of 16, seed, agreement counts for shifts 1..16):", best)
print("inverse bundles before filtering:", len(partners)//2,
      "orbits passing own test:", len(passing))

def compatible(g, h):
    inv = inverse(g)
    return all(f == inv or agreements(g, f) == 1 for f in passing[h])

bundles = [(g, h) for g, h in partners.items()
           if g < h and g in passing and h in passing and compatible(g, h)]
G = nx.Graph()
G.add_nodes_from(range(len(bundles)))
for i, j in combinations(G, 2):
    if all(compatible(g, h) for g in bundles[i] for h in bundles[j]):
        G.add_edge(i, j)
clique = max(nx.find_cliques(G), key=len, default=[])
print("bundle graph vertices:", len(G), "edges:", G.number_of_edges(),
      "clique number:", len(clique))

if len(clique) >= 8:
    chosen = [bundles[i] for i in clique[:8]]
    F = {f for bundle in chosen for g in bundle for f in passing[g]}
    assert len(F) == 272 and all(inverse(g) in F for g in F)
    assert all(g[g[x]] != x for g in F for x in X)
    pair_counts = Counter(agreements(g, h) for g, h in combinations(F, 2)
                          if h != inverse(g))
    assert pair_counts == {1: 272*270//2}
    print("verified seeds (translate and include inverses):",
          [tuple(g) for g, h in chosen], "noninverse pair counts:", dict(pair_counts))
```
