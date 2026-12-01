```python
from collections import Counter
from functools import cache

arms = (15, 12, 2, 1)
n = 1 + sum(arms)
adj = [[] for _ in range(n)]
end = 0
for L in arms:
    u = 0
    for v in range(end + 1, end + L + 1):
        adj[u].append(v)
        adj[v].append(u)
        u = v
    end += L

def parts(s, hi):
    if s == 0:
        yield ()
    for x in range(min(s, hi), 0, -1):
        for tail in parts(s - x, x):
            yield (x,) + tail

@cache
def fits(p, c):
    if not p:
        return True
    x = p[0]
    return any(fits(p[1:], c[:i] + (a-x,) + c[i+1:])
               for i, a in enumerate(c) if a >= x)

types = list(parts(n, n))
covered = sum(fits(p[1:], arms) for p in types)
print("types, types realized with largest part at hub:", len(types), covered, flush=True)
print("degree-4 vertices and adjacent leaf counts:",
      [(v, sum(len(adj[w]) == 1 for w in adj[v]))
       for v in range(n) if len(adj[v]) == 4], flush=True)

# State (a, q): size of the component still attached to u,
# and the sorted sizes of all components already cut off.
def cuts(u, parent):
    d = {(1, ()): 1}
    for v in adj[u]:
        if v == parent:
            continue
        child = cuts(v, u)
        h = Counter()
        for (a, q), f in d.items():
            for (b, r), g in child.items():
                merged = q + r
                h[a+b, tuple(sorted(merged))] += f*g
                h[a, tuple(sorted(merged + (b,)))] += f*g
        d = h
    return d

counts = Counter()
for (a, q), f in cuts(0, -1).items():
    counts[tuple(sorted(q + (a,), reverse=True))] += f
assert sum(counts.values()) == 1 << (n-1)
print("cut sets counted, missing types:",
      sum(counts.values()), sum(p not in counts for p in types))

# Theorem 4.1 groups cut sets by the number r of even components.
k = (n-3)//2
A = [0]*(k+1)
for p, f in counts.items():
    odd = [x for x in p if x % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[len(p)-1] += f*odd[0]
print("A_r (sum of odd block orders with multiplicity):", A)
print("coefficient:", sum((-1)**(k-r) * 2**r * a for r, a in enumerate(A)))
```
