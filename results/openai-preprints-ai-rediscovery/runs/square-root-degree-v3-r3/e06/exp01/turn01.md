```python
from itertools import permutations
from collections import Counter
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

n = 6
N = 1 << n
T = 0x7ff8eca8eac8e001
f = [(T >> x) & 1 for x in range(N)]

# U is a direction space. Extend by a highest-pivot row, once per coset of U.
spaces = [((), (0,))]
for i in range(n):
    new = []
    for basis, U in spaces:
        for t in range(1 << i):
            if min(t ^ u for u in U) == t:
                b = t + (1 << i)
                new.append((basis + (b,), U + tuple(b ^ u for u in U)))
    spaces += new

cells = {}
for basis, U in spaces:
    multiplicities = Counter(sum(((b >> i) & 1) << j for j,b in enumerate(basis))
                             for i in range(n))
    c = n - sum(k % 2 for a,k in multiplicities.items() if a)
    for t in range(N):
        A = tuple(sorted(t ^ u for u in U))
        if A[0] == t and all(f[x] == f[t] for x in A):
            cells[A] = c

# Signed coordinate permutations preserving the two-color partition.
G = []
for p in permutations(range(n)):
    xs = [sum(((x >> i) & 1) << p[i] for i in range(n)) for x in range(N)]
    for b in range(N):
        e = f[0] ^ f[b]
        if all((f[x] ^ f[y ^ b]) == e for x,y in enumerate(xs)):
            G.append(tuple(y ^ b for y in xs))
def orbits(elements, image):
    remaining = set(elements)
    out = []
    while remaining:
        a = min(remaining)
        o = {image(g, a) for g in G}
        assert o <= remaining
        remaining -= o
        out.append(sorted(o))
    return out
X = orbits(range(N), lambda g,x: g[x])
C = orbits(cells, lambda g,A: tuple(sorted(g[x] for x in A)))
M = [[sum(o[0] in A for A in s) for s in C] for o in X]
cost = [Q(len(s)*len(s[0])*cells[s[0]], N) for s in C]
res = linprog(np.array(cost, float), A_eq=M, b_eq=np.ones(len(X)), method="highs")
assert res.success
w = [Q(float(v)).limit_denominator(100000) for v in res.x]
h = [Q(float(v)).limit_denominator(100000)*N/len(o) for v,o in zip(res.eqlin.marginals,X)]
hx = {x:v for o,v in zip(X,h) for x in o}
assert min(w) >= 0 and all(sum(a*b for a,b in zip(row,w)) == 1 for row in M)
assert all(sum(hx[x] for x in A) <= len(A)*c for A,c in cells.items())
opt = sum(a*b for a,b in zip(cost,w))
assert opt == sum(hx.values())/N
print("spaces, mono cells, group, point/cell orbit counts:",len(spaces),len(cells),len(G),len(X),len(C))
print("exact optimum:",opt)
print("primal: representative, orbit size, cost, weight per cell")
for s,a in zip(C,w):
    if a: print(s[0],len(s),cells[s[0]],a)
print("dual: point orbit, value")
for o,v in zip(X,h): print(o,v)
```
