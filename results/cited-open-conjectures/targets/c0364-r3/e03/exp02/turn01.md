```python
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import product
from math import ceil, lcm

import numpy as np
from scipy.optimize import linprog

# x = (b2,b3,b4,b5,c3,c4,c5), where b and c count twos and threes.
# x >= 0, sum(b) = sum(c) = 2. The lattice word forces b1=c1=c2=0.
# Each other LR slack is K + D*x + F*p, p=(t*q1,...,t*q5,t*g1,...,t*g4).
U = np.eye(17, dtype=np.int64)
one, zero = U[0], 0 * U[0]
q, g = U[8:13], U[13:17]
b = [zero, *U[1:5]]
c = [zero, zero, *U[5:8]]
lam = (4,4,2,2,0)
nu = (6,4,4,4,2)
a = [(nu[i]-lam[i])*one + q[i] - b[i] - c[i] for i in range(5)]
rows = list(a)
for i in range(4):
    gap = (lam[i]-lam[i+1])*one + q[i+1] + g[i]
    rows.extend((gap-a[i+1],
                 gap+a[i]-a[i+1]-b[i+1],
                 gap+a[i]+b[i]-a[i+1]-b[i+1]-c[i+1]))
for i in range(5):
    rows.extend((sum(a[:i], zero)-sum(b[:i+1], zero),
                 sum(b[:i], zero)-sum(c[:i+1], zero)))
S = np.array(rows)
K, D, F = S[:,0], S[:,1:8], S[:,8:]
assert (F >= 0).all()

def compositions(n, k):
    if k == 1:
        yield (n,)
    else:
        for i in range(n+1):
            for tail in compositions(n-i, k-1):
                yield (i, *tail)

X = np.array([u+v for u,v in product(compositions(2,4), compositions(2,3))])
base_slack = K + X @ D.T
seed = (base_slack >= 0).all(axis=1)
assert seed.sum() == 3
names = ("q1","q2","q3","q4","q5","g1","g2","g3","g4")
def label(m):
    return "+".join(s for j,s in enumerate(names) if m >> j & 1) or "empty"

models = {}
counts = {}
for m in range(512):
    gain = F @ np.array([(m >> j) & 1 for j in range(9)])
    keep = gain == 0
    unit_ok = (base_slack + gain >= 0).all(axis=1)
    Q_ok = (base_slack[:,keep] >= 0).all(axis=1)
    counts[m] = (int(unit_ok.sum()), int(Q_ok.sum()))
    models[m] = (gain, keep)

print("seed x:", X[seed].tolist())
print("(unit base count, stabilized base count): number of supports")
print(sorted(Counter(counts.values()).items()))
bad = {m for m,(n,_) in counts.items() if n > 3}
good = {m for m,(_,n) in counts.items() if n == 3}
print("maximal stabilized base-three supports:",
      [label(m) for m in sorted(good) if not any(m != j and m & j == m for j in good)])
for m in sorted(bad):
    if not any(j != m and j & m == j for j in bad):
        gain,_ = models[m]
        extra = (base_slack + gain >= 0).all(axis=1) & ~seed
        print("minimal excluded support, fourth x:", label(m), X[extra][0].tolist())
print("unit base three but stabilized base >3:", len(set(range(512))-good-bad), flush=True)

# HiGHS only proposes primal/dual vectors. Accept an optimum only after
# checking feasibility and strong duality in exact integer arithmetic.
E = np.array([[1,1,1,1,0,0,0],[0,0,0,0,1,1,1]], dtype=np.int64)
tot = np.array([2,2], dtype=np.int64)
def rational_vector(values):
    w = [Fraction(float(t)).limit_denominator(4096) for t in values]
    d = lcm(*(t.denominator for t in w))
    assert d <= 100000
    return np.array([int(t*d) for t in w], dtype=np.int64), d

@lru_cache(None)
def minimum(system, objective):
    T = np.array(system, dtype=np.int64).reshape(-1,8)
    A, rhs = T[:,:7], T[:,7]
    cost = np.array(objective, dtype=np.int64)
    r = linprog(cost, A_ub=A, b_ub=rhs, A_eq=E, b_eq=tot,
                bounds=(0,None), method="highs")
    assert r.success, r.message
    v, dv = rational_vector(r.x)
    yz, dy = rational_vector([*r.ineqlin.marginals, *r.eqlin.marginals])
    y, z = yz[:len(A)], yz[len(A):]
    assert (v >= 0).all() and (A @ v <= rhs*dv).all() and (E @ v == tot*dv).all()
    assert (y <= 0).all() and (A.T @ y + E.T @ z <= cost*dy).all()
    primal = Fraction(int(cost @ v), dv)
    assert primal == Fraction(int(rhs @ y + tot @ z), dy)
    return primal

thresholds, geometries = Counter(), Counter()
V = np.eye(7, dtype=np.int64)
for m,(gain,keep) in models.items():
    system = tuple(sorted(set(tuple(map(int, (*(-d), k)))
                              for d,k in zip(D[keep],K[keep]) if np.any(d))))
    assert all(k >= 0 for d,k in zip(D[keep],K[keep]) if not np.any(d))
    threshold = 0
    for i in np.flatnonzero(gain):
        slack_min = int(K[i]) + minimum(system, tuple(D[i]))
        threshold = max(threshold, ceil(-slack_min / int(gain[i])))
    thresholds[threshold] += 1
    if m in good:
        # Vanishing of these five maxima forces x=(0,s,2-s,0,0,s,2-s).
        objectives = [V[0], V[3], V[4], V[1]-V[5], V[5]-V[1]]
        maxima = tuple(-minimum(system, tuple(-w)) for w in objectives)
        geometries[tuple(map(str,maxima))] += 1

print("exact stabilization threshold for binary representatives: supports",
      sorted(thresholds.items()))
print("base-three Q: maxima of (b2,b5,c3,b3-c4,c4-b3): supports",
      dict(geometries))
print("distinct rationally certified LP optima:", minimum.cache_info().currsize)
```
