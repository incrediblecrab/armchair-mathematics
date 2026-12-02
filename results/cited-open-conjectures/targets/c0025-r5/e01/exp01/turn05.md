```python
from collections import Counter, defaultdict
from fractions import Fraction
from math import gcd
import numpy as np
from sympy import Matrix

q = 8
I = np.eye(4, dtype=np.int64)
A = np.array([[2,-1,0,0],[-1,2,-2,0],[0,-1,2,-1],[0,0,-1,2]])
S = [I - np.outer(I[:,i], A[i]) for i in range(4)]
F = 2 * I[:,::-1] @ np.diag([1,1,2,2])
W, seen = [I], {I.tobytes()}
for w in W:
    for s in S:
        v = w @ s
        if v.tobytes() not in seen:
            W.append(v)
            seen.add(v.tobytes())
W = np.array(W)
assert len(W) == 1152
roots = np.unique((A @ W).reshape(-1,4), axis=0)
assert len(roots) == 48

def rep(word):
    w = I
    for j in word:
        w = w @ S[int(j)-1]
    return w

def torus(w):
    K = Matrix(w @ F-I)
    n = abs(int(K.det()))
    gens = np.array(K.adjugate(), dtype=np.int64).T % n
    zero = (0,0,0,0)
    pts, todo = {zero}, [zero]
    for x in todo:
        for v in gens:
            y = tuple((v+x) % n)
            if y not in pts:
                pts.add(y)
                todo.append(y)
    assert len(pts) == n
    return n,pts

# Semisimple conjugacy is Weyl conjugacy on the algebraic torus;
# connected centralizers ensure no rational splitting. Normalize each
# point to its exact order d before identifying Weyl orbits.
cache = {}
def semisimple_key(n,x):
    h = gcd(n,*x)
    d = n//h
    v = tuple(a//h for a in x)
    if (d,v) not in cache:
        orbit = set(map(tuple,(W @ np.array(v)) % d))
        k = d,min(orbit)
        for z in orbit:
            cache[d,z] = k
    return cache[d,v]

words = ["","1","2","12","232","1232","121321","12132132",
         "1213214321","121321324321","121321324321324321"]
torus_orders = defaultdict(set)
levi = set()
for word in words:
    n,pts = torus(rep(word))
    for x in pts:
        k = semisimple_key(n,x)
        torus_orders[k].add(n)
        if word in ("","1"):
            levi.add(k)

regular = Counter()
singular = Counter()
for (d,v),orders in torus_orders.items():
    if (d,v) in levi:
        continue
    subsystem = roots[(roots @ np.array(v)) % d == 0]
    if not len(subsystem):
        assert len(orders) == 1
        regular[d,next(iter(orders))] += 1
    else:
        rank = Matrix(subsystem).rank()
        singular[d,len(subsystem),rank,tuple(sorted(orders))] += 1

print("Non-Levi regular semisimple classes (element order, centralizer, multiplicity):")
for (d,n),c in sorted(regular.items()):
    print(d,n,c)
print("Non-Levi singular semisimple classes (order, root count, rank, torus orders):",
      sorted(singular.items()))

# For each B2 centralizer the Ree map exchanges long and short roots:
# the derived factor is Sz(8). Its center is trivial in characteristic
# 2, so the centralizer is the direct product with its central torus.
# Sz(8) has torus orders 5,7,13, so their common scaling gives |Z^F|.
# Its unipotent classes have orders 1,2,4,4 and centralizers
# |Sz(8)|, q^2, 2q, 2q, respectively.
sz = q*q*(q*q+1)*(q-1)
cols = Counter(regular)
print("Additional zero classes (semisimple order, unipotent order, centralizer, multiplicity):")
for (d,nroots,rank,orders),c in sorted(singular.items()):
    assert (nroots,rank) == (8,2)
    z = gcd(*orders)
    assert orders == tuple(z*a for a in (5,7,13))
    assert d in (5,13) and d == z
    for u,b,k in [(1,sz,1),(2,q*q,1),(4,2*q,2)]:
        print(d,u,z*b,c*k)
        cols[d*u,z*b] += c*k

group = q**12*(q**6+1)*(q**4-1)*(q**3+1)*(q-1)
delta = sum(Fraction(c,b) for (d,b),c in cols.items())
assert all(group % b == 0 for d,b in cols)
assert delta == Fraction(200343287,323749075)
print("All zero classes aggregated by centralizer order:")
by_centralizer = Counter()
for (d,b),c in cols.items():
    by_centralizer[b] += c
print(sorted(by_centralizer.items()))
print("Number of zero classes, exact class sum, derangement count:",
      sum(cols.values()),delta,delta*group)
```
