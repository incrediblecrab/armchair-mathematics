```python
from collections import Counter
from math import comb
from sympy import Symbol, factor

# Root at 0. Each nonroot vertex has a smaller-numbered parent.
parent = [-1] + list(range(19)) + [8, 8, 9]
n = len(parent)
degree = [0] * n
for v in range(1, n):
    degree[v] += 1
    degree[parent[v]] += 1

hist = Counter()
size = [1] * n
closed = []

def enumerate_cuts(v):
    if v == 0:
        hist[tuple(sorted(closed + [size[0]]))] += 1
        return
    p, m = parent[v], size[v]
    size[p] += m                 # Keep edge (p,v).
    enumerate_cuts(v - 1)
    size[p] -= m
    closed.append(m)             # Cut edge (p,v); this component is complete.
    enumerate_cuts(v - 1)
    closed.pop()

enumerate_cuts(n - 1)

def partitions(total, least=1):
    if total == 0:
        yield ()
    for first in range(least, total + 1):
        for rest in partitions(total - first, first):
            yield (first,) + rest

expected = set(partitions(n))
by_cuts = Counter()
A = Counter()
for parts, count in hist.items():
    r = len(parts) - 1
    by_cuts[r] += count
    odd = [d for d in parts if d % 2]
    if len(odd) == 1 and odd[0] >= 3:
        A[r] += count * odd[0]

assert all(by_cuts[r] == comb(n - 1, r) for r in range(n))
x = Symbol("x")
poly = sum(a * x**r for r, a in A.items())
k = (n - 3) // 2

print("n, maximum degree, degree-4 vertices:", n, max(degree),
      [v for v in range(n) if degree[v] == 4])
print("cut sets, distinct types, p(n):", hist.total(), len(hist), len(expected))
print("missing types:", sorted(expected - hist.keys()))
print("b_(3,2^10):", hist[(2,) * k + (3,)])
print("A coefficients, constant first:", [A[r] for r in range(k + 1)])
print("A(x) factored:", factor(poly))
print("[e_(3,2^10)] X_T by Theorem 4.1:", (-1)**k * poly.subs(x, -2))
```
