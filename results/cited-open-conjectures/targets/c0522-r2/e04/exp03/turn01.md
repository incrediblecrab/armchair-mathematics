```python
from collections import defaultdict
from itertools import combinations
from math import comb
import numpy as np

D = {s: frozenset((1, 10, s, 11-s)) for s in (2, 3, 4, 5)}
by_diff = {d: s for s, d in D.items()}
slides = {(s, v, w) for s, d in D.items()
          for v in d for w in set(range(1, 11)) - d}

# Multiplication by a unit fixes 0 and transports both the root and the slide.
orbits = defaultdict(list)
for s, v, w in sorted(slides):
    images = []
    for a in range(1, 11):
        d = frozenset(a*x % 11 for x in D[s])
        if d in by_diff:
            images.append((by_diff[d], a*v % 11, a*w % 11))
    orbits[min(images)].append((s, v, w))
assert len(slides) == 96 and sum(map(len, orbits.values())) == 96

n = 22
full = (1 << n) - 1
pop = np.zeros(full + 1, dtype=np.uint8)
for i in range(n):
    pop[1 << i:2 << i] = 1 + pop[:1 << i]
eight = np.flatnonzero(pop == 8).astype(np.int32)
ten = np.flatnonzero(pop == 10).astype(np.int32)
del pop
assert len(ten) == comb(22, 10) == 646646

print("labeled slides:", len(slides), "unit-orbit representatives:", len(orbits))
print("Columns: (s,v,w), multiplicity, min P10, min P12, directed failures,"
      " forced edges/total, min P10 after any one deletion", flush=True)

for rep, orbit in sorted(orbits.items()):
    s, v, w = rep
    root = {(a, b) for a, b in combinations(range(11), 2) if b-a in D[s]}
    root.remove((0, v))
    root.add((0, w))
    root = sorted(root)
    assert len(root) == n
    bits = [(1 << a) | (1 << b) for a, b in root]
    edges = [(i, j) for i, j in combinations(range(n), 2) if not bits[i] & bits[j]]
    deg = [0]*n
    for i, j in edges:
        deg[i] += 1
        deg[j] += 1
    assert min(deg) == 14 and len(edges) == 164

    # For each mask with largest vertex j, sum over partners i of j.
    # Each reshape splits masks by the bit for i without copying.
    # Counts are exact: even K22 has only 21!! < 2**63 perfect matchings.
    p = np.zeros(full + 1, dtype=np.int64)
    p[0] = 1
    for j in range(n):
        h = 1 << j
        for i in range(j):
            if bits[i] & bits[j]:
                continue
            shape = (-1, 2, 1 << i)
            p[h:2*h].reshape(shape)[:, 1, :] += p[:h].reshape(shape)[:, 0, :]

    p10, p12 = p[ten], p[full ^ ten]
    lo10, lo12 = int(p10.min()), int(p12.min())
    bad = np.flatnonzero((p12 > 0) & (p10 == 0))
    assert p12.max() > 0
    if bad.size:
        t = int(bad[0])
        print(rep, len(orbit), lo10, lo12, len(bad), "not extendable",
              "first failing S:", [root[i] for i in range(n) if int(ten[t]) >> i & 1],
              "P(complement):", int(p12[t]), flush=True)
        continue

    forced = {}
    removable = None
    worst = lo10
    for i in range(n):
        without_i = eight[(eight & (1 << i)) == 0]
        for j in range(i+1, n):
            if bits[i] & bits[j]:
                continue
            q = (1 << i) | (1 << j)
            t = without_i[(without_i & (1 << j)) == 0]
            m = t | q
            # m runs through every ten-set containing the edge ij.
            # Exactly P(t) perfect matchings on m use that edge.
            residual = p[m] - p[t]
            low = int(residual.min())
            assert low >= 0
            worst = min(worst, low)
            if low == 0:
                hit = np.flatnonzero((residual == 0) & (p[m] > 0) & (p[full ^ m] > 0))
                if hit.size:
                    z = int(hit[0])
                    forced[(i, j)] = (int(m[z]), int(p[m[z]]), int(p[full ^ m[z]]))
                    continue
            if removable is None:
                unchanged = int(p10[(ten & q) != q].min())
                removable = (root[i], root[j], min(unchanged, low))

    print(rep, len(orbit), lo10, lo12, 0, f"{len(forced)}/{len(edges)}", worst,
          "first removable edge and its exact min:", removable, flush=True)
    if len(forced) == len(edges):
        print("COUNTEREXAMPLE:", rep, "lexicographic root-edge labels:", root,
              "edge -> (ten-set bitmask, P(S)=P(S-xy), P(complement)):", forced,
              flush=True)
```
