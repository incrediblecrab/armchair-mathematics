```python
from collections import Counter, defaultdict, deque
from fractions import Fraction as F
import sympy as sp

# Quotient by the span of 0x149f << j, 0 <= j <= 10.
g = 0x149f
r = g.bit_length() - 1
def rem(v):
    while v.bit_length() > r:
        v ^= g << (v.bit_length() - 1 - r)
    return v

N = 1 << r
gens = [rem(1 << j) for j in range(23)]
assert len(set(gens)) == 23 and 0 not in gens
dist = [-1] * N
dist[0] = 0
queue = deque([0])
while queue:
    v = queue.popleft()
    for s in gens:
        z = v ^ s
        if dist[z] == -1:
            dist[z] = dist[v] + 1
            queue.append(z)
assert min(dist) == 0
d = max(dist)

profiles = defaultdict(set)
for v, h in enumerate(dist):
    counts = Counter(dist[v ^ s] - h for s in gens)
    profiles[h].add(tuple(counts[j] for j in (-1, 0, 1)))
assert all(len(p) == 1 for p in profiles.values())
print("Factor (layer, size, (c,a,b)):", [
    (i, dist.count(i), next(iter(profiles[i]))) for i in range(d + 1)])

def chi(t, v):
    return 1 - 2 * ((t & v).bit_count() % 2)

eig = [sum(chi(t, s) for s in gens) for t in range(N)]
theta = sorted(set(eig), reverse=True)[1]
first = [t for t, e in enumerate(eig) if e == theta]
print("Factor theta1, multiplicity:", theta, len(first))

values = defaultdict(set)
for v, h in enumerate(dist):
    values[h].add(F(sum(chi(t, v) for t in first), len(first)))
assert all(len(p) == 1 for p in values.values())
u = [next(iter(values[i])) for i in range(d + 1)]
print("Factor cosines:", *u)
print("Factor eligible scores:", [(i, i*i*(1-u[1])/(1-u[i]))
      for i in range(d//2 + 1, d + 1)])

a = rem((1 << 23) - 1)
print("Explicit syndromes (hex, layer):",
      [(hex(v), dist[v]) for v in (a, a ^ 1, a ^ 3, 15, 7, 1)])
assert [dist[v] for v in (a, a ^ 1, a ^ 3, 15, 7, 1)] == [7, 6, 5, 4, 3, 1]

# Product eigenvalues add. Its first nonconstant characters have exactly
# one first-eigenvalue block, so the normalized projection averages cosines.
m = sp.symbols("m", integer=True, positive=True)
D = d*m
def gap(*changed):
    return sp.factor(1 - ((m-len(changed))*u[d] + sum(u[i] for i in changed))/m)

Y0, Y1, Ysplit, Ysingle = gap(), gap(6), gap(6, 6), gap(5)
print("1 - product inner product at D, D-1, D-2 split, D-2 single:",
      Y0, Y1, Ysplit, Ysingle)
print("Same-layer gap difference (single minus split):", sp.factor(Ysingle-Ysplit))
print("Split cross-margins vs D, D-1:",
      sp.expand((D-2)**2*Y0 - D**2*Ysplit),
      sp.expand((D-2)**2*Y1 - (D-1)**2*Ysplit))
print("m=2 pair scores (D, D-1, D-2 split, D-2 single):", [
    sp.factor((h**2*(1-u[1])/(m*Y)).subs(m, 2))
    for h, Y in [(D,Y0), (D-1,Y1), (D-2,Ysplit), (D-2,Ysingle)]])

def inward(v):
    return sum(dist[v ^ s] == dist[v] - 1 for s in gens)
print("Layer-4 inward neighbors: (15,0,...) vs (7,1,...)",
      inward(15), inward(7) + inward(1))
```
