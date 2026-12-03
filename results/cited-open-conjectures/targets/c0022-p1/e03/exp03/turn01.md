```python
from collections import Counter, deque
from fractions import Fraction
from functools import reduce
from operator import xor
import sympy as sp

# t=2: coordinates are the nonzero 5-bit vectors. The parity-check
# rows of the shortened code are the punctured degree <= 2 monomials.
t = 2
m = 2*t + 1
n = 2**m - 1
points = range(1, n + 1)
monomials = [a for a in range(n + 1) if a.bit_count() <= t]
rows = [sum(1 << (x-1) for x in points if x & a == a) for a in monomials]
cols = [sum(1 << j for j, a in enumerate(monomials) if x & a == a)
        for x in points]

def syndrome(points):
    return reduce(xor, (cols[x-1] for x in points), 0)

dist = [-1] * (1 << len(rows))
dist[0] = 0
queue = deque([0])
while queue:
    s = queue.popleft()
    for c in cols:
        v = s ^ c
        if dist[v] == -1:
            dist[v] = dist[s] + 1
            queue.append(v)
assert min(dist) == 0
print("t=2 shell sizes:", sorted(Counter(dist).items()))
for support in ([4, 5, 6, 7], [1, 2, 3, 4]):
    s = syndrome(support)
    print("support, depth, backward count:", support, dist[s],
          sum(dist[s ^ c] == dist[s]-1 for c in cols))

dual = [0]
for row in rows:
    dual += [w ^ row for w in dual]
D = min(w.bit_count() for w in dual if w)
minimum = [w for w in dual if w.bit_count() == D]
print("dual minimum weight, multiplicity, theta1:", D, len(minimum), n-2*D)

def projection(mask):
    return Fraction(sum(1 - 2*((mask & w).bit_count() % 2) for w in minimum),
                    len(minimum))

edge = projection(1)
for flips in (2, 1, 0):
    mask = ((1 << n)-1) ^ ((1 << flips)-1)
    depth = dist[syndrome(x for x in points if mask >> (x-1) & 1)]
    u = projection(mask)
    print("flips, depth, normalized projection, pair score:",
          flips, depth, u, depth**2 * (1-edge)/(1-u))

# Exact all-t comparisons, with D=2^(t+1)-1.
z = sp.symbols("D", positive=True)
N = (z*z + 2*z - 1)/2
X = z/N
Y = X*(N-2*z+1)/(N-1)
q0 = z**2*X
q1 = (z-1)**2*X/(1-X)
q2 = (z-2)**2*X/(1-X-Y)
print("Q_D - Q_(D-1):", sp.factor(q0-q1))
print("Q_(D-1) - Q_(D-2):", sp.factor(q1-q2))
```
