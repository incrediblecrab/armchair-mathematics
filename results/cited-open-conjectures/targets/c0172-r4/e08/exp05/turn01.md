```python
import numpy as np
from itertools import combinations

# 0 is the surviving pole. A is the deleted vertex's rim; B[i] is
# opposite edge A[i]A[i+1]. Length means the number of inserted vertices.
A = list(range(1, 6))
B = list(range(6, 11))
cap = [(0, B[i-1], B[i]) for i in range(5)]
belt = [(A[i], B[i-1], B[i]) for i in range(5)]
old = cap + belt

def core(lengths):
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
            assert u != v
            adj[u].add(v)
            adj[v].add(u)
    return adj

def count(lengths, marks, direct=False, universal=False):
    n, faces = core(lengths)
    adj = neighborhoods(n, faces)
    assert min(map(len, adj)) >= 3
    touched = {v for f in marks for v in f}
    edges = list(marks) + [adj[v] for v in range(n) if universal or v not in touched]
    size = 1 << (n-1)
    words = np.arange(size, dtype=np.int64) << 1  # bit 0 pinned to zero
    ok = np.ones(size, dtype=bool)
    for e in edges:
        mask = sum(1 << v for v in e)
        z = words & mask
        ok &= (z != 0) & (z != mask)
    bsize = int(ok.sum())
    h = ok.astype(np.int64)
    s = 1
    while s < size:
        blocks = h.reshape(-1, 2*s)
        left = blocks[:, :s].copy()
        right = blocks[:, s:]
        blocks[:, :s] = left + right
        right[:] = left - right
        s *= 2
    assert size * bsize**2 < 2**63  # bounds even the sum of absolute cubes
    numerator = int((h**3).sum())
    assert numerator % size == 0
    ans = numerator // size
    if direct:
        good = np.flatnonzero(ok)
        independent = sum(int(ok[p ^ good].sum()) for p in good)
        assert independent == ans
        print("direct ordered XOR pairs:", independent)
        if ans:
            for p in good:
                qs = good[ok[p ^ good]]
                if len(qs):
                    q = int(qs[0])
                    p = int(p)
                    break
            c = [0] + [((p >> j) & 1) + 2*((q >> j) & 1) for j in range(n-1)]
            fullfaces = [f for f in faces if f not in marks]
            for f in marks:
                missing, = set(range(4)) - {c[v] for v in f}
                w = len(c)
                c.append(missing)
                fullfaces.extend((u, v, w) for u, v in combinations(f, 2))
            fulladj = neighborhoods(len(c), fullfaces)
            seen = [len({c[u] for u in ns}) for ns in fulladj]
            assert all(k >= min(len(ns), 3) for ns, k in zip(fulladj, seen))
            print("full witness (centers in mark order):", ''.join(map(str, c)),
                  "open-neighborhood histogram:", {k:seen.count(k) for k in set(seen)})
    return bsize, ans

L = (1, 2, 1, 2, 1)
print("initial |B|, pinned extendible-core count:", count(L, cap, direct=True))
print("initial, unmarked:", count(L, []))
print("initial, all ten surviving old faces marked:", count(L, old))
print("initial, all ten faces rainbow AND every core neighborhood valid:", count(L, old, universal=True))
for lengths in [(1,1,1,1,1), (2,1,1,1,1), (2,2,1,1,1),
                (2,2,2,1,1), (2,2,2,2,1), (2,2,2,2,2)]:
    print("cap marks", lengths, count(lengths, cap))
```
