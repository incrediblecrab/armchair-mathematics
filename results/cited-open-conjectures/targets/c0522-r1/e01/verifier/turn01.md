```python
from itertools import combinations

k = 2
V = set(range(1, 7))
E = ((1, 2), (3, 4), (5, 6))

def audit(edges):
    matchings = []
    perfect = []
    for r in range(len(edges) + 1):
        for m in combinations(edges, r):
            covered = {v for e in m for v in e}
            if len(covered) != 2 * r:
                continue
            if r == k:
                matchings.append(m)
            if covered == V:
                perfect.append(m)
    extensions = {m: [p for p in perfect if set(m).issubset(p)]
                  for m in matchings}
    extendable = len(V) >= 2*k + 2 and bool(matchings) and all(extensions.values())
    print("perfect:", perfect, "extensions:", extensions, "extendable:", extendable)
    return extendable

print("G")
original = audit(E)
deletions = []
for e in E:
    print("G minus", e)
    deletions.append(audit(tuple(f for f in E if f != e)))

degrees = [sum(v in e for e in E) for v in sorted(V)]
allowed = {k + 1, 2*k, 2*k + 1}
minimal = original and not any(deletions)
print("order:", len(V), "4k:", 4*k, "degrees:", degrees, "allowed:", sorted(allowed))
print("refutes:", minimal and len(V) <= 4*k and min(degrees) not in allowed)
```
