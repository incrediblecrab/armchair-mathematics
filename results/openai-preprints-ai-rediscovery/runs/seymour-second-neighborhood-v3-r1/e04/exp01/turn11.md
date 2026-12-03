```python
from collections import Counter
from itertools import combinations

V = tuple(range(10))
F = {v: {u for u in V if (u-v) % 11 in {1, 3, 4, 5, 9}} for v in V}
C = (0, 3, 8)
def witnesses(i, j):
    return {k for k in F[i] if j in F[k]}
def private(v, u):
    return {j for j in F[u] - F[v] - {v} if witnesses(v, j) == {u}}
def incoming(H, u):
    return {i for i in V if i != u and u not in F[i]
            and witnesses(i, u) and witnesses(i, u) <= H}
marked = [(v, u) for v in V if len(F[v]) == 5 for u in F[v] if not private(v,u)]
print("marked arcs, cycle arcs:", len(marked), [(v,C[(i+1)%3]) in marked for i,v in enumerate(C)])
allpairs = Counter()
for v,u in sorted(marked):
    for w in V:
        if w == v or u not in F[w]:
            continue
        H = {v,w}
        J = incoming(H,u)
        joint = {j for j in J if witnesses(j,u) == H}
        lost = witnesses(v,u) == {w}
        dirty = bool(private(w,u))
        allpairs[lost, dirty, bool(J), bool(joint)] += 1
        if (v,u) in tuple(zip(C,C[1:]+C[:1])):
            print((v,u),"partner",w,"v-witnesses",sorted(witnesses(v,u)),
                  "private(w)",sorted(private(w,u)),"outside losers",sorted(J),
                  "joint-only",sorted(joint))
print("type: (clean coefficient drops, partner dirty, outside loss, joint-only loss)")
print(sorted(allpairs.items()))
```

