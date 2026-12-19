```python
from collections import Counter
from itertools import product
from math import comb, lcm
import sympy as sp

t = sp.symbols("t")
cycles = [(1, 1, 1), (2, 1), (3,)]
sizes = [1, 3, 2]
irreps = [(1, 1, 1), (1, -1, 1), (2, 0, -1)]

def seed_count(k, c):
    # At (x,w) in kS, write x=v*(1,1,1)-a, a>=0,
    # sum(a)=r=(k-w)/2, 0<=v<=r. Then 6v=2*sum(x)+k-w.
    n = 0
    for x in product(range(-k, k+1), repeat=len(c)):
        s = sum(length * value for length, value in zip(c, x))
        for w in range(-k, k+1):
            b = k-w
            n += 0 <= 2*s+b <= 3*b and 6*max(x) <= 2*s+b
    return n

q = []
for c in cycles:
    D, d = lcm(*c), len(c)+1
    # Fixed vertices are convex combinations of orbit averages, so the
    # fixed Ehrhart quasipolynomial has period dividing D and degree <= d.
    # Its series times (1-t^D)^(d+1) has degree strictly below D*(d+1).
    counts = [seed_count(k, c) for k in range(D*(d+1))]
    H = sum(t**k * sum((-1)**j * comb(d+1, j) * counts[k-D*j]
                        for j in range(k//D+1)) for k in range(len(counts)))
    det = (1-t)**2 * sp.prod(1-t**length for length in c)
    Q = sp.Poly(sp.cancel(det*H/(1-t**D)**(d+1)), t, domain=sp.ZZ)
    q.append(Q)
    print("seed cycles, fixed counts, numerator:", c, counts, Q.as_expr())

words = {a for a in product(range(3), repeat=5) if sum(a) % 3 == 0}
def act(a, sign, j):
    return tuple(sign*a[(i-j) % 5] % 3 for i in range(5))
def height(a):
    return sum(x != 0 for x in a)

unseen = words.copy()
orbits = Counter()
while unseen:
    a = min(unseen)
    orb = {act(a, sign, j) for sign in (-1, 1) for j in range(5)}
    unseen.difference_update(orb)
    orbits[height(a), len(orb)] += 1
print("box (height, orbit size) -> orbit count:", sorted(orbits.items()))

phi = {}
for i, c in enumerate(cycles):
    sign = (-1)**(3-len(c))
    for j in range(5):
        box = sum(t**height(a) for a in words if act(a, sign, j) == a)
        phi[i,j] = q[i] * sp.Poly(box, t, domain=sp.ZZ)
    assert all(phi[i,j] == phi[i,1] for j in range(1,5))

print("degree: multiplicities (triv, sign, std), first for trivial C5,"
      " then for EACH nontrivial C5 character")
for k in range(1 + max(p.degree() for p in phi.values())):
    row = []
    for weight in (4, -1):  # sum of a C5 character over the four nonidentities
        for char in irreps:
            n = sum(sizes[i]*char[i]*(phi[i,0].nth(k) + weight*phi[i,1].nth(k))
                    for i in range(3))
            assert n % 30 == 0
            row.append(int(n//30))
    print(k, row[:3], row[3:])
    assert min(row) >= 0

vol = [[int(phi[i,j].eval(1)) for i in range(3)] for j in (0,1)]
print("volume by S3 class for C5 identity, generator:", vol)
# Since ord(g) is coprime to 5, Fix_X(g,z)=Fix_{X^z}(g).
forced = sum(s*v*e for s,v,e in zip(sizes, vol[1], irreps[1]))
assert forced % 6 == 0
print("forced sign multiplicity on X^z:", forced//6)
```
