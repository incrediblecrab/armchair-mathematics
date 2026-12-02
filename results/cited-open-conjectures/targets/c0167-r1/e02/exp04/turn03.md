```python
from collections import Counter
from itertools import combinations
import sympy as sp

# Rebuild the finite scan's closest graph directly, without using its quotient.
k = 24
z = 2*k
edges = set(combinations(range(k), 2)) | set(combinations(range(k, 2*k), 2))
edges.update((x, y) for x in (0, 1) for y in (k, k+1))
edges.remove((0, k))
edges.update([(0, z), (k, z)])

degrees = Counter(v for edge in edges for v in edge)
classes = Counter(tuple(sorted((degrees[u], degrees[v]))) for u, v in edges)
R = sp.simplify(sum(n / sp.sqrt(a*b) for (a, b), n in classes.items()))
print("n, m, degree-pair edge counts:", len(degrees), len(edges), sorted(classes.items()))
print("exact R:", R)

x = sp.symbols("x")
M = sp.eye(z+1)
for u, v in edges:
    M[u, v] = M[v, u] = 1
p = sp.Poly(M.charpoly(x).as_expr(), x)
assert p.eval(23) and p.eval(24)
print("A+I factor, multiplicity, roots in (23,24), roots above 24:")
for f, mult in p.factor_list()[1]:
    print(f.as_expr(), mult, f.count_roots(23, 24), f.count_roots(24, sp.oo))
```
