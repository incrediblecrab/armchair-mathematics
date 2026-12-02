```python
from collections import Counter

# Independent check of (a,b)=(5,4): enumerate all cuts of the labeled tree.
n = 23
parent = {v: v - 1 for v in range(2, 21)}
parent.update({21: 9, 22: 9, 23: 10})
size = [1] * (n + 1)
closed = []
types = Counter()

def enumerate_cuts(v):
    if v == 1:
        types[tuple(sorted(closed + [size[1]]))] += 1
        return
    # Every child has a larger label, so its edge has already been decided.
    s, u = size[v], parent[v]
    closed.append(s)                 # cut v--u
    enumerate_cuts(v - 1)
    closed.pop()
    size[u] += s                     # keep v--u
    enumerate_cuts(v - 1)
    size[u] -= s

enumerate_cuts(n)
p = [1] + [0] * n
for d in range(1, n + 1):
    for m in range(d, n + 1):
        p[m] += p[m - d]

k = (n - 3) // 2
H = [0] * (k + 1)
bins = [0, 0, 0]
for t, multiplicity in types.items():
    bins[min(2, t.count(1))] += 1
    odd = [d for d in t if d % 2]
    if len(odd) == 1 and odd[0] >= 3:
        H[len(t) - 1] += multiplicity * odd[0]

assert types.total() == 2**len(parent)
print("cuts enumerated:", types.total())
print("distinct cut types, p(23):", len(types), p[n])
print("distinct types by 0, 1, >=2 singletons:", bins)
print("cuts of type (3,2^10):", types[(2,) * k + (3,)])
print("H_f:", H)
print("Theorem 4.1 coefficient:",
      sum((-1)**(k-f) * 2**f * h for f, h in enumerate(H)))
```
