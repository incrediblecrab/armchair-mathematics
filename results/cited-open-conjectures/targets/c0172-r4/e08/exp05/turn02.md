```python
import numpy as np
from itertools import combinations
from collections import Counter

A = list(range(1, 6))
B = list(range(6, 11))
cap = [(0, B[i-1], B[i]) for i in range(5)]
belt = [(A[i], B[i-1], B[i]) for i in range(5)]
old = cap + belt
L = (1, 2, 1, 2, 1)

def faces_for(lengths):
    faces = old.copy()
    n = 11
    for i, t in enumerate(lengths):
        path = [A[i], *range(n, n+t), A[(i+1) % 5]]
        n += t
        faces.extend((u, v, B[i]) for u, v in zip(path, path[1:]))
    return n, faces

def neighborhoods(n, faces):
    adj = [set() for _ in range(n)]
    for f in faces:
        for u, v in combinations(f, 2):
            adj[u].add(v)
            adj[v].add(u)
    return adj

# Find an original proper template. Interior neighborhoods here remain
# present after every split; the five A-neighborhoods do not.
_, faces0 = faces_for((0,)*5)
adj0 = neighborhoods(11, faces0)
colors = [-1]*11
colors[0], colors[B[0]], colors[B[1]] = 0, 1, 2
order = B[2:] + A
templates = []
def search(j):
    if j == len(order):
        if all(len({colors[u] for u in adj0[v]}) >= 3 for v in [0]+B):
            templates.append(tuple(colors))
        return
    v = order[j]
    used = {colors[u] for u in adj0[v]}
    for c in range(4):
        if c not in used:
            colors[v] = c
            search(j+1)
            colors[v] = -1
search(0)
assert templates
dynamic = [c for c in templates if all(len({c[u] for u in adj0[v]}) >= 3 for v in A)]
print("normalized proper interior-valid templates:", len(templates),
      "also valid on original rim:", len(dynamic))
print("template (pole,A0..A4,B0..B4):", ''.join(map(str,min(dynamic or templates))), flush=True)

# Exact table over all 2^10 markings at the specified initial lengths.
n, faces = faces_for(L)
adj = neighborhoods(n, faces)
N = 1 << (n-1)
words = np.arange(N, dtype=np.int32) << 1
def nonconstant(e):
    m = sum(1 << v for v in e)
    z = words & m
    return (z != 0) & (z != m)

markok = [nonconstant(f) for f in old]
nbrok = [nonconstant(ns) for ns in adj]
incident = [sum(1 << j for j, f in enumerate(old) if v in f) for v in range(n)]
base = np.logical_and.reduce([nbrok[v] for v in range(n) if not incident[v]])
def exact(mask):
    ok = base.copy()
    for j in range(10):
        if mask >> j & 1:
            ok &= markok[j]
    for v in range(11):
        if not (incident[v] & mask):
            ok &= nbrok[v]
    b = int(ok.sum())
    h = ok.astype(np.int32)
    k = 1
    while k < N:
        blocks = h.reshape(-1, 2*k)
        x, y = blocks[:, :k], blocks[:, k:]
        saved = x.copy()
        np.add(saved, y, out=x)
        np.subtract(saved, y, out=y)
        k *= 2
    assert N*b*b < 2**63
    h = h.astype(np.int64)
    s = int((h*h*h).sum())
    assert s % N == 0
    return s//N, b

table = [exact(mask) for mask in range(1024)]
assert table[31] == (105096, 3550)
assert table[0][0] == 2594424 and table[-1][0] == 270336
counts = [p for p, b in table]
for label, value in [('min',min(counts)), ('max',max(counts))]:
    masks = [hex(i) for i, p in enumerate(counts) if p == value]
    print(label, value, "mask(s), bits cap0..4 then belt0..4:", masks)
print("zero counts:", counts.count(0), "distinct counts:", len(set(counts)))
print("min by number of marks:",
      [min(counts[m] for m in range(1024) if m.bit_count()==k) for k in range(11)])
```

