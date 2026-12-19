```python
import itertools
from collections import Counter
import networkx as nx
import numpy as np

G = nx.icosahedral_graph()
E = sorted(tuple(sorted(e)) for e in G.edges())
idx = {e: i for i, e in enumerate(E)}
bits = np.array([1 << i for i in range(30)], dtype=np.uint32)

# Canonical edge-set representative: minimum integer over all automorphisms.
autos = list(nx.algorithms.isomorphism.GraphMatcher(G, G).isomorphisms_iter())
assert len(autos) == 120
image = np.array([[1 << idx[tuple(sorted((f[u], f[v])))] for f in autos]
                  for u, v in E], dtype=np.uint32)
lut = np.zeros((3, 1024, 120), dtype=np.uint32)
for j in range(3):
    for x in range(1, 1024):
        b = x & -x
        lut[j, x] = lut[j, x ^ b] | image[10*j + b.bit_length()-1]

def canonical(xs):
    ans = np.empty_like(xs)
    for i in range(0, len(xs), 1024):
        x = xs[i:i+1024]
        ans[i:i+len(x)] = (lut[0, x & 1023] | lut[1, (x >> 10) & 1023]
                            | lut[2, x >> 20]).min(axis=1)
    return np.unique(ans)

# Bit m in allowed[i] means that terminal mask m is independent on edge i.
full = (1 << 4096) - 1
allowed = [sum(1 << m for m in range(4096)
               if (m & ((1 << u) | (1 << v))) != ((1 << u) | (1 << v)))
           for u, v in E]

def classify(s):
    adj = [[] for _ in range(12)]
    masks = full
    while s:
        b = s & -s
        i = b.bit_length()-1
        u, v = E[i]
        adj[u].append(v)
        adj[v].append(u)
        masks &= allowed[i]
        s ^= b
    side = [-1]*12
    shape = []
    for u in range(12):
        if not adj[u] or side[u] >= 0:
            continue
        side[u] = 0
        stack = [u]
        degs = []
        while stack:
            v = stack.pop()
            degs.append(len(adj[v]))
            for w in adj[v]:
                if side[w] == side[v]:
                    return None
                if side[w] < 0:
                    side[w] = 1-side[v]
                    stack.append(w)
        shape.append(tuple(sorted(degs, reverse=True)))
    return masks.bit_count(), tuple(sorted(shape, reverse=True))

reps = np.array([0], dtype=np.uint32)
pool = []
for k in range(1, 9):
    expanded = reps[:, None] | bits
    reps = canonical(np.unique(expanded[expanded != reps[:, None]]))
    keep, strata = [], []
    for x in reps:
        s = int(x)
        result = classify(s)
        if result is None:
            continue
        keep.append(s)
        nmask, shape = result
        if k >= 5 and (len(shape) > 1 or shape[0][0] >= 3):
            strata.append((nmask, s, shape))
            pool.append((nmask, s, shape))
    reps = np.array(keep, dtype=np.uint32)
    if strata:
        hist = Counter(n for n, s, shape in strata)
        print("unit edges, bipartite orbits, branching/disconnected orbits,"
              " three lowest (mask count,orbit count):",
              k, len(keep), len(strata), sorted(hist.items())[:3], flush=True)

triangles = [tuple(idx[e] for e in itertools.combinations(t, 2))
             for t in itertools.combinations(range(12), 3)
             if all(e in idx for e in itertools.combinations(t, 2))]
ok = [v for v in itertools.product(range(1, 5), repeat=3)
      if 2*max(v) <= sum(v) <= 9]

def triangle_domains(s):
    D = [{4} if s >> i & 1 else {1, 2, 3} for i in range(30)]
    while True:
        changed = False
        for tri in triangles:
            rows = [r for r in ok if all(r[j] in D[e] for j, e in enumerate(tri))]
            if not rows:
                return None
            for j, e in enumerate(tri):
                d = {r[j] for r in rows}
                if d != D[e]:
                    D[e] = d
                    changed = True
        if not changed:
            return D

nmin = min(n for n, s, shape in pool)
first = []
for n, s, shape in pool:
    if n == nmin:
        d = triangle_domains(s)
        raw = 0 if d is None else int(np.prod([len(x) for x in d], dtype=np.int64))
        first.append((raw, s, shape))
print("global minimum masks, number of orbits attaining it:", nmin, len(first))
print("first representatives sorted by triangle-domain product"
      " (an upper bound, not an eligible-profile count):")
for raw, s, shape in sorted(first)[:16]:
    print("S =", s, "edges =", [i for i in range(30) if s >> i & 1],
          "domain product =", raw, "component degrees =", shape)
```
