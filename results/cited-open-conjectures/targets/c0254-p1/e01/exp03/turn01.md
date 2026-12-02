```python
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random
import numpy as np

# Local labels 0,...,9 index the lexicographically ordered pairs of 0,...,4.
V = list(combinations(range(5), 2))
E = tuple((u, v) for u, v in combinations(range(10), 2)
          if set(V[u]).isdisjoint(V[v]))
cuts = tuple((e, f) for e, f in combinations(E, 2) if set(e).isdisjoint(f))
assert len(E) == 15 and len(cuts) == 75

@lru_cache(None)
def local(cut):
    ports = cut[0] + cut[1]
    edges = [e for e in E if e not in cut]
    rows = []
    for mask in range(1024):
        color = [(mask >> v) & 1 for v in range(10)]
        deg = [0] * 10
        for u, v in edges:
            if color[u] == color[v]:
                deg[u] += 1
                deg[v] += 1
        if max(deg) > 1:
            continue
        d = 2 * mask.bit_count() - 10
        assert d in (-2, 0, 2)
        if d == 0:
            assert any(color[u] == color[v] and (deg[u] or deg[v])
                       for u, v in cut)
        rows.append((mask, d, tuple(2 * color[v] + deg[v] for v in ports)))
    return rows

neighbors = [tuple(j for j in range(5) if j != i) for i in range(5)]
K = np.array([[a // 2 != b // 2 or (a % 2 == b % 2 == 0)
               for b in range(4)] for a in range(4)], dtype=np.int64)

def wiring(seed):
    rng = Random(seed)
    blocks = []
    for _ in range(5):
        cut = rng.choice(cuts)
        perm = list(range(4))
        rng.shuffle(perm)
        blocks.append((cut, tuple(perm)))
    return blocks

def joined(blocks):
    # F counts choices on processed blocks by their individual imbalances
    # (one base-3 digit per block) and by states of all exposed ports.
    F = np.ones(1, dtype=np.int64)
    frontier = []
    for i, (cut, perm) in enumerate(blocks):
        A = np.zeros((4, 4, 4, 4, 3), dtype=np.int64)
        for mask, d, sig in local(cut):
            A[tuple(sig[p] for p in perm) + (1 + d // 2,)] += 1
        for k in range(i):
            A = np.moveaxis(np.tensordot(K, A, axes=([1], [k])), 0, k)
        incoming = [(j, i) for j in range(i)]
        axes = [1 + frontier.index(e) for e in incoming]
        F = np.tensordot(F, A, axes=(axes, list(range(i))))
        frontier = [e for e in frontier if e not in incoming]
        frontier += [(i, j) for j in range(i + 1, 5)]
        F = np.moveaxis(F, -1, 1).reshape((3 ** (i + 1),) + (4,) * len(frontier))
    return F

digits = list(product(range(3), repeat=5))
totals = np.array([2 * (sum(t) - 5) for t in digits])
balanced_index = digits.index((1,) * 5)
ds = tuple(range(-10, 11, 2))
print("local row counts (-2,0,+2) -> number of cuts:",
      dict(Counter(tuple(sum(d == t for _, d, _ in local(cut)) for t in (-2, 0, 2))
                   for cut in cuts)))
print("balanced boundary color patterns (ports in deleted-edge order), first cut of each row-count type:")
seen = set()
for cut in cuts:
    rows = local(cut)
    key = tuple(sum(d == t for _, d, _ in rows) for t in (-2, 0, 2))
    if key not in seen:
        seen.add(key)
        print(cut, key, sorted({''.join(str(s // 2) for s in sig)
                               for _, d, sig in rows if d == 0}))

records = []
for seed in range(256):
    F = joined(wiring(seed))
    profile = tuple(int(F[totals == d].sum()) for d in ds)
    assert profile == profile[::-1] and np.array_equal(F, F[::-1])
    records.append((profile, int(F[balanced_index])))

print("global support -> number of seeds:",
      dict(Counter(tuple(d for d, n in zip(ds, p) if n) for p, _ in records)))
print("seeds with five compatible balanced blocks:", sum(b > 0 for _, b in records))
print("seeds with a bisection using unbalanced blocks:",
      sum(p[5] > b for p, b in records))
for name, values in [
    ("all bisections", [p[5] for p, _ in records]),
    ("all-block-balanced bisections", [b for _, b in records]),
    ("bisections using unbalanced blocks", [p[5] - b for p, b in records])
]:
    s = sorted(values)
    print(name, "min, middle two, max:", s[0], s[127:129], s[-1],
          "first minimum seed:", values.index(s[0]))

seed = min(range(256), key=lambda s: records[s][0][5])
blocks = wiring(seed)
print("minimum-bisection seed:", seed, "counts in D order", ds, records[seed])

# Recover one actual coloring, checking its components on the assembled graph.
target = next((d for d in (0, 2, -2) if records[seed][0][ds.index(d)]), None)
if target is None:
    print("CANDIDATE cuts/permutations:", blocks)
else:
    rows = []
    port_lists = []
    for cut, perm in blocks:
        ports = cut[0] + cut[1]
        port_lists.append(tuple(ports[p] for p in perm))
        rows.append([(mask, d, tuple(sig[p] for p in perm))
                     for mask, d, sig in local(cut)])
    def recover(chosen, d):
        i = len(chosen)
        if abs(target - d) > 2 * (5 - i):
            return None
        if i == 5:
            return chosen
        for row in rows[i]:
            if all(K[chosen[j][2][neighbors[j].index(i)], row[2][j]] for j in range(i)):
                ans = recover(chosen + [row], d + row[1])
                if ans is not None:
                    return ans
        return None
    witness = recover([], 0)
    assert witness is not None
    edges = [(10*i+u, 10*i+v) for i, (cut, _) in enumerate(blocks)
             for u, v in E if (u, v) not in cut]
    edges += [(10*i + port_lists[i][neighbors[i].index(j)],
               10*j + port_lists[j][neighbors[j].index(i)])
              for i, j in combinations(range(5), 2)]
    adj = [set() for _ in range(50)]
    for u, v in edges:
        adj[u].add(v)
        adj[v].add(u)
    assert len(edges) == 75 and all(len(n) == 3 for n in adj)
    colors = [(row[0] >> v) & 1 for row in witness for v in range(10)]
    assert 2 * sum(colors) - 50 == target
    assert all(sum(colors[u] == colors[v] for u in adj[v]) <= 1 for v in range(50))
    print("cuts:", [cut for cut, _ in blocks])
    print("ports in increasing K5-neighbor order:", port_lists)
    print("black masks (bit v = vertex v):", [row[0] for row in witness])
    print("local D:", [row[1] for row in witness], "black vertices:", sum(colors),
          "monochromatic edges:", sum(colors[u] == colors[v] for u, v in edges))
```
