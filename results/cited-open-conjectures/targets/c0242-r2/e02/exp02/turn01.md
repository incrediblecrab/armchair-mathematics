```python
from collections import Counter
from itertools import product
from math import comb
import numpy as np

N, n, a = 33551, 33554, 12814
P = 2**61 - 1
band = range(a - 11, a + 13)
C = [comb(N, band.start)]
for k in band[:-1]:
    C.append(C[-1] * (N - k) // (k + 1))
assert C[11] + C[12] == C[13]

def residues(weights):
    v = np.zeros(1, dtype=np.int64)
    for w in weights:
        r = w % P
        v = np.concatenate(((v - r) % P, v, (v + r) % P))
    return v

def digits(i):
    out = []
    for _ in range(12):
        i, r = divmod(int(i), 3)
        out.append(r - 1)
    return tuple(out)

left = residues(C[:12])
order = np.argsort(left)
left = left[order]
target = (-residues(C[12:])) % P
lo = left.searchsorted(target, side="left")
hi = left.searchsorted(target, side="right")
relations = []
for j in np.flatnonzero(lo < hi):
    for i in order[lo[j]:hi[j]]:
        d = digits(i) + digits(j)
        if sum(w * t for w, t in zip(C, d)) == 0:
            relations.append(d)
relations.sort()
control = (0,) * 11 + (1, 1, -1) + (0,) * 10
assert control in relations and tuple(-v for v in control) in relations
print("half-list size, modular matches, integer relations:",
      len(left), int((hi - lo).sum()), len(relations))
for i, d in enumerate(relations):
    print("relation", i, [(k, t) for k, t in zip(band, d) if t])
del left, order, target, lo, hi

# Contract the equality edges common to every pair of endpoint relations.
parent = list(range(n + 1))
def root(x):
    while parent[x] != x:
        parent[x] = parent[parent[x]]
        x = parent[x]
    return x

for s in (0, 3):
    for k in range((N + 1) // 2):
        if k not in band:
            u, v = root(s + k), root(s + N - k)
            parent[u] = v

ids, representatives, cell = {}, [], []
for k in range(n + 1):
    r = root(k)
    if r not in ids:
        ids[r] = len(ids)
        representatives.append(k)
    cell.append(ids[r])
h = len(ids)
edges = {s: [(cell[s+k], cell[s+N-k], 1 if k % 2 == 0 else -1)
             for k in band] for s in (0, 3)}

# Each entry aggregates exact signed binomial weights, not residues.
rows = [[0] * h for _ in range(4)]
b = 1
for k in range(N + 1):
    w = -b if k % 2 else b
    for s in range(4):
        rows[s][cell[s+k]] += w
    b = b * (N - k) // (k + 1)
assert all(sum(row) == 0 for row in rows)

def assignments(d0, d3):
    adj = [[] for _ in range(h)]
    for s, d in ((0, d0), (3, d3)):
        for (u, v, sign), t in zip(edges[s], d):
            diff = sign * t  # F(u) - F(v)
            adj[u].append((v, -diff))
            adj[v].append((u, diff))
    offset = [None] * h
    parts, choices = [], []
    for u in range(h):
        if offset[u] is not None:
            continue
        offset[u] = 0
        part, stack = [], [u]
        while stack:
            x = stack.pop()
            part.append(x)
            for y, step in adj[x]:
                z = offset[x] + step
                if offset[y] is None:
                    offset[y] = z
                    stack.append(y)
                elif offset[y] != z:
                    return
        allowed = [bit for bit in (0, 1)
                   if all(bit + offset[x] in (0, 1) for x in part)]
        if not allowed:
            return
        parts.append(part)
        choices.append(allowed)
    for seeds in product(*choices):
        bits = [0] * h
        for bit, part in zip(seeds, parts):
            for x in part:
                bits[x] = bit + offset[x]
        yield bits, [(representatives[p[0]], z) for p, z in zip(parts, seeds)]

def independent_moments(bits):
    moments = [0] * 4
    b = 1
    for k, c in enumerate(cell):
        if bits[c]:
            term = -b if k % 2 else b
            for j in range(4):
                moments[j] += term
                term *= k
        b = b * (n - k) // (k + 1)
    return moments

counts = Counter()
rejections = Counter()
for (i, d0), (j, d3) in product(enumerate(relations), repeat=2):
    local = [0] * 4
    for bits, seeds in assignments(d0, d3):
        W = [sum(w for w, bit in zip(row, bits) if bit) for row in rows]
        assert W[0] == W[3] == 0
        if min(bits) == max(bits):
            counts["constant"] += 1
            assert W == [0] * 4
            continue
        local[0] += 1
        local[1] += W[1] == 0
        local[2] += W[2] == 0
        if W[1] == 0 and W[2] != 0:
            rejections[W[2] % 65537] += 1
        if W[1] == W[2] == 0:
            local[3] += 1
            m = independent_moments(bits)
            assert m == [0] * 4
            if counts["certificates_printed"] == 0:
                print("CERTIFICATE: n, relation IDs (s=0,3), (weight,F(weight))"
                      " seeds, integer moments:", n, (i, j), seeds, m)
                counts["certificates_printed"] += 1
    counts.update(dict(zip(("nonconstant", "also_s1", "also_s2", "all_four"), local)))
    if local[0] or len(relations) <= 8:
        print("relation pair", (i, j), "nonconstant / also s1 / also s2 / all:", local)
print("totals:", {k: counts[k] for k in
      ("constant", "nonconstant", "also_s1", "also_s2", "all_four")})
print("s2 residues mod 65537 among nonconstant s1 passes rejected by s2:",
      sorted(rejections.items()))
```
