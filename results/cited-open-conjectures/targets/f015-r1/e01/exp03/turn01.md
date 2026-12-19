```python
from collections import Counter
from functools import lru_cache
from math import comb
import numpy as np

# One-based edge labels; bit k of a mask selects optional orbit k.
forced = {(1,3), (2,3), (1,4), (2,4), (3,3)}
optional = [
    {(1,1), (2,2)}, {(1,2), (2,1)}, {(3,1), (3,2)},
    {(4,1), (4,2)}, {(3,4)}, {(4,3)}, {(4,4)}
]

def connected(edges):
    adj = [set() for _ in range(8)]
    for i, j in edges:
        u, v = i-1, j+3
        adj[u].add(v)
        adj[v].add(u)
    seen, todo = {0}, [0]
    while todo:
        for v in adj[todo.pop()] - seen:
            seen.add(v)
            todo.append(v)
    return len(seen) == 8

bits = np.array([[(s >> i) & 1 for i in range(4)] for s in range(16)],
                dtype=np.int16)

@lru_cache(None)
def subset_sums(m, fixed):
    margins = [(a,b,c,m-a-b-c)
               for a in range(m+1) for b in range(m-a+1)
               if not fixed or a == b
               for c in range(m-a-b+1)]
    return bits @ np.array(margins, dtype=np.int16).T

def count(m, fixed, inequalities):
    x = subset_sums(m, fixed)
    ok = np.ones((x.shape[1], x.shape[1]), dtype=bool)
    for s, n in inequalities:
        ok &= x[s,:,None] <= x[n,None,:]
    return int(np.count_nonzero(ok))

def numerator(counts, exponent, step):
    return [sum((-1)**j * comb(exponent,j) * counts[i-step*j]
                for j in range(min(i//step, exponent)+1))
            for i in range(len(counts))]

def trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return tuple(p)

def cancel(p):
    p = trim(p)
    for k in range(3):
        if sum(p[::2]) != sum(p[1::2]):
            return 3-k, p
        q = []
        for b in p[:-1]:
            q.append(b - (q[-1] if q else 0))
        assert q and q[-1] == p[-1]
        p = trim(q)
    return 0, p

poles, by_edges, poly_types = Counter(), Counter(), Counter()
samples, bad = {}, []
for mask in range(128):
    edges = forced.union(*(orbit for k, orbit in enumerate(optional)
                           if mask & (1 << k)))
    if not connected(edges):
        continue
    row = [sum(1 << (j-1) for i,j in edges if i == r) for r in range(1,5)]
    inequalities = []
    for s in range(1,15):
        n = 0
        for i in range(4):
            if s & (1 << i):
                n |= row[i]
        if n != 15:
            inequalities.append((s,n))

    E = [count(m, False, inequalities) for m in range(8)]
    F = [count(m, True, inequalities) for m in range(12)]
    h = trim(numerator(E, 7, 1))
    B = trim(numerator(F, 5, 2))
    assert len(h) <= 7 and len(B) <= 10
    pole, v = cancel(B)  # H*(g) = v(t)/(1+t)^pole in reduced form at -1
    poles[pole] += 1
    by_edges[len(edges),pole] += 1
    samples.setdefault(pole, dict(mask=mask, edges=sorted(edges),
                                  E=E[:7], F=F[:10], h=h, B=B, v=v))
    if pole == 0:
        poly_types[h,v] += 1
        for i in range(max(len(h),len(v))):
            a = h[i] if i < len(h) else 0
            b = v[i] if i < len(v) else 0
            assert (a-b) % 2 == 0
            if a < abs(b):
                bad.append((mask, sorted(edges), h, v, i, (a+b)//2, (a-b)//2))

print("128 masks; connected:", sum(poles.values()))
print("connected counts by residual pole order:", sorted(poles.items()))
print("edge count: (connected, polynomial)")
for n in sorted({n for n,p in by_edges}):
    print(n, (sum(by_edges[n,p] for p in range(4)), by_edges[n,0]))
print("polynomial (H_e,H_g) pairs and frequencies:", sorted(poly_types.items()))
print("one exact count certificate per pole order:", sorted(samples.items()))
print("negative multiplicities:", bad)
```
