```python
from collections import Counter
import networkx as nx

H = "H"
T = nx.Graph()
for L in (15, 12, 2, 1):
    nx.add_path(T, [H] + [(L, i) for i in range(1, L + 1)])
assert nx.is_tree(T)
n = len(T)
print("vertices, edges, degree counts:", n, T.number_of_edges(), sorted(Counter(dict(T.degree()).values()).items()))
print("degree-4 vertices and their leaf neighbors:",
      [(v, [u for u in T[v] if T.degree(u) == 1]) for v in T if T.degree(v) == 4])

# Count edge cuts, retaining the size of the component still open at v.
def subtree(v, parent):
    states = Counter({(1, ()): 1})
    for u in T[v]:
        if u == parent:
            continue
        child = subtree(u, v)
        new = Counter()
        for (a, P), x in states.items():
            for (b, Q), y in child.items():
                m = x * y
                new[a + b, tuple(sorted(P + Q))] += m       # keep vu
                new[a, tuple(sorted(P + Q + (b,)))] += m    # cut vu
        states = new
    return states

counts = Counter()
for (a, P), m in subtree(H, None).items():
    counts[tuple(sorted(P + (a,)))] += m
assert sum(counts.values()) == 2 ** T.number_of_edges()

def partitions(s, lo=1):
    if s == 0:
        yield ()
    for i in range(lo, s + 1):
        for rest in partitions(s - i, i):
            yield (i,) + rest

expected = set(partitions(n))
print("expected, realized, missing, extra:", len(expected), len(counts),
      len(expected - counts.keys()), len(counts.keys() - expected))
print("realized without singletons:", sum(mu[0] >= 2 for mu in counts))
print("total cut sets:", sum(counts.values()))

k = (n - 3) // 2
assert n == 3 + 2 * k
# Theorem 2.3: an even row uses only 2-bricks and has weight 2.
# The unique odd row d=3+2j has one tiling ending in 3 and j ending in 2.
positive = negative = 0
for mu, multiplicity in counts.items():
    odd = [d for d in mu if d % 2]
    if len(odd) != 1 or odd[0] < 3:
        continue
    weight = odd[0] * 2 ** (len(mu) - 1)
    if (k + 1 - len(mu)) % 2:
        negative += multiplicity * weight
    else:
        positive += multiplicity * weight
print("positive subtotal, negative magnitude, coefficient:", positive, negative, positive - negative)
```
