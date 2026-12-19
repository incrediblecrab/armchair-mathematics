```python
from itertools import product
from collections import Counter
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Test output translations only. No symmetry on the eight input slots.
# For beta:x->x+d, h flipping all eight slots belongs to the input code.
# Every lift y of the beta-parallel matching satisfies h*y*beta=y.
# Unique coverage of an odd y therefore requires t=h*t*h, so t is a
# within-slot flip. EVERY ordering of EACH of the 15 parallel matchings
# must be active. Now test these pins jointly, not as 15 separate pins.
#
# Average activity first over orderings, then over affine output
# relabelings. The latter is a relaxation, not an extra assumption:
# affine maps preserve the set of forced matchings. A flip of two edges
# has two ordered neighbors per unordered neighbor. Thus (4I+A)p=4,
# 0<=p<=1 on unordered matchings. Maximize p on the parallel orbit.
cols = []
for a in range(1,16):
    for b in range(1,16):
        if b == a:
            continue
        span = {0,a,b,a^b}
        for c in set(range(16))-span:
            span3 = span | {x^c for x in span}
            for d in set(range(16))-span3:
                cols.append((a,b,c,d))
cols = np.array(cols, dtype=np.uint8)
linear = np.zeros((len(cols),16), dtype=np.uint8)
for x in range(16):
    for k in range(4):
        if x>>k&1:
            linear[:,x] ^= cols[:,k]
g = (linear[:,None,:] ^ np.arange(16,dtype=np.uint8)[None,:,None]).reshape(-1,16)
assert g.shape == (322560,16)
inv = np.argsort(g,axis=1).astype(np.uint8)
rr = np.arange(len(g))[:,None]

def key(m):
    return sum(int(v) << (4*i) for i,v in enumerate(m))

def orbit(m):
    p = g[rr,np.array(m,dtype=np.uint8)[inv]]
    packed = np.ascontiguousarray(p[:,::2] | (p[:,1::2]<<4))
    return np.unique(packed.view('<u8').ravel())

def neighbors(m):
    edges = [(i,j) for i,j in enumerate(m) if i<j]
    for k,(a,b) in enumerate(edges):
        for c,d in edges[:k]:
            for u,v in ((c,d),(d,c)):
                q = list(m)
                q[a],q[u],q[b],q[v] = u,a,v,b
                yield tuple(q)

reps, orbs = [], []
def orbit_id(m):
    k = np.uint64(key(m))
    for j,S in enumerate(orbs):
        t = S.searchsorted(k)
        if t < len(S) and S[t] == k:
            return j
    reps.append(m)
    orbs.append(orbit(m))
    return len(orbs)-1

assert orbit_id(tuple(x^1 for x in range(16))) == 0
rows = []
while len(rows)<len(reps):
    rows.append(Counter(orbit_id(m) for m in neighbors(reps[len(rows)])))
sizes = list(map(len,orbs))
assert sizes[0] == 15 and sum(sizes)==2027025
A = sp.Matrix([[r[j] for j in range(len(rows))] for r in rows])
assert all(sum(r.values())==56 for r in rows)
assert sp.diag(*sizes)*A == A.T*sp.diag(*sizes)
Q = A + 4*sp.eye(len(rows))
b = sp.ones(len(rows),1)*4
N = Q.nullspace()
print("affine matching orbits, kernel dimension, parallel orbit:",len(rows),len(N),sizes[0])
print("orbit sizes:",sizes)
# Start with the exact constant solution and optimize in the exact kernel.
D = sp.Matrix.hstack(*N) if N else sp.zeros(len(rows),0)
p0 = sp.ones(len(rows),1)/15
if N:
    H = D.col_join(-D)
    h = (sp.ones(len(rows),1)-p0).col_join(p0)
    cost = -D[0,:].T
    res = linprog(np.array(cost,float).ravel(), A_ub=np.array(H,float),
                  b_ub=np.array(h,float).ravel(), bounds=(None,None),method="highs")
    assert res.success
    def rat(x):
        return sp.Rational(float(x)).limit_denominator(10**7)
    v = sp.Matrix([rat(x) for x in res.x])
    dual = sp.Matrix([rat(-x) for x in res.ineqlin.marginals])
    p = p0+D*v
    assert min(dual)>=0 and H.T*dual == -cost
    assert p[0] == p0[0]+(h.T*dual)[0]
    print("nonzero exact upper-bound multipliers (0-based upper then lower rows):",
          [(i,t) for i,t in enumerate(dual) if t])
else:
    p=p0
assert Q*p==b and min(p)>=0 and max(p)<=1
print("exact maximum average activity on the forced parallel matchings:",p[0])
print("exact maximizing profile histogram:",Counter(p))
print("profile in BFS order:",list(p))
```
