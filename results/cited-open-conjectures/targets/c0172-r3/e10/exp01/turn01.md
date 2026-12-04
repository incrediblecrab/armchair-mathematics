```python
from itertools import combinations, product
from collections import Counter
from math import perm
from pysat.solvers import Minisat22

# A hub-colored-0 fan has path x_0,...,x_L. Keep both end pairs and
# the precise mask supplied to the hub. Junction demands are left open.
T = {(a,b,a,b,(1<<a)|(1<<b)) for a,b in product(range(4), repeat=2)}
tables = []
for L in range(1,65):
    if T in tables:
        j = tables.index(T) + 1
        print("fan table repeats: lengths", j, L, "period", L-j)
        break
    tables.append(T)
    T = {(a,b,z,w,m|(1<<w)) for a,b,y,z,m in T for w in range(1,4)
         if y != 0 and y != w}
print("fan table sizes:", [len(t) for t in tables])

def replaces(long, short):
    # Every short realization has a long realization with identical
    # junction data and at least the same colors supplied to the hub.
    return all(any((a,b,y,z,s) in long for s in range(16) if s&m == m)
               for a,b,y,z,m in short)
for i,t in enumerate(tables,1):
    print("length", i, "can lift solutions from lengths",
          [j for j,s in enumerate(tables[:i],1) if replaces(t,s)])

# Exact core projection for the 27-vertex regression, including core maps
# that are not solutions on the peeled graph. Rim variables are unrestricted.
r = 22
walk = (0,1,2,0,3,4)
lens = (4,3,4,4,4,3)
N = [set() for _ in range(r+5)]
def edge(u,v):
    assert u != v
    N[u].add(v)
    N[v].add(u)
p = 0
for i,(h,L) in enumerate(zip(walk,lens)):
    edge(r+h, r+walk[(i+1)%len(walk)])
    for d in range(L):
        edge((p+d)%r,(p+d+1)%r)
    for d in range(L+1):
        edge((p+d)%r,r+h)
    p += L
assert p == r and sum(map(len,N)) == 112

def deficit(c):
    return sum(max(0,min(3,len(ns))-len({c[w] for w in ns})) for ns in N)
given = tuple(map(int,"120023001100110011000131332"))
print("given witness deficit:", deficit(given))
coreN = [{w-r for w in N[v] if w>=r} for v in range(r,r+5)]
X = lambda v,c: 1+4*v+c
clauses = []
for v,ns in enumerate(N):
    clauses.append([X(v,c) for c in range(4)])
    clauses.extend([-X(v,a),-X(v,b)] for a,b in combinations(range(4),2))
    for forbidden in combinations(range(4), min(3,len(ns))-1):
        clauses.append([X(w,c) for w in ns for c in range(4) if c not in forbidden])

hist = Counter()
with Minisat22(bootstrap_with=clauses) as solver:
    for t in product(range(4), repeat=5):
        if any(c > 1+max(t[:i],default=-1) for i,c in enumerate(t)):
            continue
        cv = all(len({t[w] for w in ns}) >= min(3,len(ns)) for ns in coreN)
        ok = solver.solve(assumptions=[X(r+i,c) for i,c in enumerate(t)])
        if ok:
            m = set(solver.get_model())
            c = tuple(next(j for j in range(4) if X(v,j) in m) for v in range(r+5))
            assert c[r:] == t and deficit(c) == 0
        hist[cv,ok] += perm(4,len(set(t)))
print("regression labeled core maps (valid on core, extends on disk):", sorted(hist.items()))
assert sum(hist.values()) == 4**5
```
