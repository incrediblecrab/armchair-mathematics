```python
from collections import Counter, defaultdict
from functools import cache
from itertools import product
from math import comb
import sympy as sp

def arc(i, j):
    return (j - i) % 5 in (1, 2)

# Enumerate rooted closed class walks, counting the root only at position zero.
profiles = Counter()
orbits = defaultdict(set)
for start in range(5):
    for steps in product((1, 2), repeat=10):
        w, v = [], start
        for step in steps:
            w.append(v)
            v = (v + step) % 5
        if v != start or any(w.count(i) != 2 for i in range(5)):
            continue
        p = tuple(sum(s == 1 for u, s in zip(w, steps) if u == i)
                  for i in range(5))
        profiles[p] += 1
        orbits[p].add(min(tuple(w[t:] + w[:t]) for t in range(10)))

print("profile: (rooted walks, rotation classes)")
for p in sorted(profiles):
    print(p, (profiles[p], len(orbits[p])))
N = sum(profiles.values())
L = sp.Matrix(5, 5, lambda i, j: 2 * int(i == j) - int(arc(i, j)))
print("total rooted walks:", N, "Laplacian cofactor:", L[1:, 1:].det())

# A class has r(r-1) distinct ordered label pairs and r equal pairs.
# Giving each equal pair weight (1+x) makes [x^j] equal to W_j.
r, x = sp.symbols("r x")
P = sp.Poly(N * (r*(r-1) + r*(1+x))**5, x)
W = [sp.factor(P.nth(j)) for j in range(6)]
C = sp.factor(P.eval(-1) / 10)
print("W_0 through W_5:", W)
print("C_2:", C, "simple fraction:", sp.factor(10*C/W[0]))

# Independent vertex-level count: fix two vertices per class and count
# Hamilton cycles rooted at vertex 0. Every such cycle has exactly one such root.
@cache
def ham(mask, last):
    if mask == (1 << 10) - 1:
        return int(arc(last // 2, 0))
    return sum(ham(mask | (1 << v), v) for v in range(10)
               if not mask & (1 << v) and arc(last // 2, v // 2))

per_set = ham(1, 0)
print("cycles on a fixed two-per-class set:", per_set)
assert sp.simplify(C - per_set * (r*(r-1)/2)**5) == 0
for size in (2, 3, 4):
    print(f"r={size}: W={[int(w.subs(r, size)) for w in W]}, "
          f"C_2={per_set * comb(size, 2)**5}")

size = 4
vertices = list(product(range(5), range(size)))
degrees = {(sum(arc(i, j) for j, b in vertices),
            sum(arc(j, i) for j, b in vertices)) for i, a in vertices}
cycle = [(i, a) for a in range(2) for i in range(5)]
assert len(set(cycle)) == 10 and all(arc(u[0], v[0])
    for u, v in zip(cycle, cycle[1:] + cycle[:1]))
print("r=4 (outdegree, indegree):", degrees, "cycle in cyclic order:", cycle)
```
