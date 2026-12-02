```python
from collections import Counter
from functools import cache

# Path 0--1--...--19, with two extra leaves at h=8 and one at q=9.
edges = [(i, i + 1) for i in range(19)] + [(8, 20), (8, 21), (9, 22)]
adj = [[] for _ in range(23)]
for u, v in edges:
    adj[u].append(v)
    adj[v].append(u)

# Count all edge-cut sets by type. The component containing the subtree
# root remains open until its edge to its parent is processed.
def subtree(u, parent):
    states = Counter({(1, ()): 1})
    for v in adj[u]:
        if v == parent:
            continue
        child = subtree(v, u)
        nxt = Counter()
        for (a, closed), x in states.items():
            for (b, other), y in child.items():
                c = closed + other
                nxt[a + b, tuple(sorted(c))] += x * y         # keep uv
                nxt[a, tuple(sorted(c + (b,)))] += x * y      # cut uv
        states = nxt
    return states

counts = Counter()
for (a, closed), multiplicity in subtree(8, -1).items():
    counts[tuple(sorted(closed + (a,)))] += multiplicity
assert sum(counts.values()) == 2**len(edges)

def partitions(n, least=1):
    if n == 0:
        yield ()
    for a in range(least, n + 1):
        for rest in partitions(n - a, a):
            yield (a,) + rest

types = list(partitions(23))
missing = [p for p in types if not counts[p]]
target = (2,) * 10 + (3,)
print("degrees of h,q; leaf neighbors of h:",
      len(adj[8]), len(adj[9]), [v for v in adj[8] if len(adj[v]) == 1])
print("edge-cut sets, types tested, missing:", sum(counts.values()), len(types), missing)
print("b_(3,2^10):", counts[target])

# Independent nonsingleton check: R(p) counts legal distinct orders by
# choosing the last part. Each legal order specifies exactly one cut set.
D = set(range(24)) - {9, 10, 12}

@cache
def R(p):
    if sum(p) not in D:
        return 0
    if not p:
        return 1
    return sum(R(p[:i] + p[i+1:]) for i in range(len(p))
               if i == 0 or p[i] != p[i-1])

ns = [p for p in types if p[0] >= 2]
assert all(R(p) == counts[p] for p in ns)
print("nonsingleton types tested, realized:", len(ns), sum(R(p) > 0 for p in ns))

# Theorem 4.1: j even blocks and one odd block d >= 3 give
# (-1)^(10-j) * 2^j * d per connected partition.
terms = [0] * 11
for p in ns:
    odds = [d for d in p if d % 2]
    if len(odds) == 1:
        j = len(p) - 1
        terms[j] += (-1)**(10 - j) * 2**j * odds[0] * counts[p]
print("signed contributions for j=0,...,10:", terms)
print("Theorem 4.1 coefficient:", sum(terms))

# Same sum directly over allowed path cuts, with no type histogram.
# E contains only even blocks; W contains exactly one odd block.
E, W = [0] * 24, [0] * 24
E[0] = 1
for t in sorted(D - {0}):
    for s in sorted(D):
        d = t - s
        if d < 2:
            break
        if d % 2 == 0:
            E[t] -= 2 * E[s]
            W[t] -= 2 * W[s]
        else:
            W[t] += d * E[s]
print("W(D):", W[23])
assert W[23] == sum(terms)
```
