```python
import time, itertools, random
import numpy as np
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm, gcd
from functools import reduce

rng = np.random.default_rng(20261203)
def matrix(A):
    S = (A @ A > 0) & (A == 0)
    np.fill_diagonal(S, False)
    return A - S.astype(int)

def isstrong(A):
    def reach(B):
        seen = np.zeros(len(B), bool)
        seen[0] = True
        for _ in range(len(B)-1):
            t = seen | np.any(B[seen], axis=0)
            if np.array_equal(seen, t):
                break
            seen = t
        return seen.all()
    return reach(A) and reach(A.T)

def primitive(x):
    q = [Fraction(float(t)).limit_denominator(10**6) for t in x]
    k = lcm(*(v.denominator for v in q))
    a = [int(k*v) for v in q]
    g = reduce(gcd, a, 0)
    return np.array([v//g for v in a], dtype=object)

def trial(A):
    n = len(A)
    M = matrix(A)
    i,j = np.nonzero(A)
    # First try a cycle in the subgraph of edges i->j for which
    # row j's first neighborhood is contained in row i's second.
    safe = A.astype(bool) & ((A @ A.T) == 0)
    indeg = safe.sum(axis=0)
    todo = list(np.flatnonzero(indeg == 0))
    k = 0
    while todo:
        v = todo.pop()
        k += 1
        for w in np.flatnonzero(safe[v]):
            indeg[w] -= 1
            if indeg[w] == 0:
                todo.append(w)
    if k < n:
        return "safe", None
    # Otherwise test the alternative system directly. Feasible => exact obstruction.
    D = np.eye(n, dtype=int)[i] - np.eye(n, dtype=int)[j]
    K = np.hstack((M[i], D))
    res = linprog(np.r_[np.ones(n),np.zeros(n)], A_ub=-K, b_ub=-np.ones(len(i)),
                  bounds=[(0,None)]*n+[(None,None)]*n, method="highs")
    if res.status == 2:
        return "no separator (numerical)", None
    assert res.success, res.message
    zp = primitive(res.x)
    assert min(zp[:n]) >= 0 and min(K @ zp) >= 1
    return "obstruction", (zp[:n].tolist(), zp[n:].tolist(), (M @ zp[:n]).tolist())

def sample(n, mode):
    if mode == 0:
        q = rng.uniform(.25,1)
        prob = np.full((n,n),.5)
    elif mode == 1: # near-transitive orientations
        q = rng.uniform(.45,1)
        prob = np.full((n,n),rng.uniform(.02,.23))
    elif mode == 2: # uneven vertex propensities for absence and orientation
        w = rng.uniform(.15,1,n)
        q = np.minimum(1, rng.uniform(.6,2.1)*np.outer(w,w))
        h = rng.normal(0,1.7,n)
        prob = 1/(1+np.exp(h[:,None]-h[None,:]))
    else: # noisy irregular blowups of a smaller random template
        t = rng.integers(3,min(7,n)+1)
        typ = rng.integers(0,t,n)
        a = rng.uniform(-1,1,(t,t))
        b = a-a.T
        prob = (.5+.48*np.sign(b))[np.ix_(typ,typ)]
        d = rng.uniform(0,1,(t,t))
        q = np.maximum(.11,np.minimum(1,d+d.T-.12))[np.ix_(typ,typ)]
    e = np.triu(rng.random((n,n)) < q,1)
    f = rng.random((n,n)) < prob
    return ((e & f) | (e & ~f).T).astype(int)

from collections import Counter
counts = Counter()
start = time.monotonic()
for k in range(120000):
    if time.monotonic()-start > 180:
        break
    n = int(rng.choice([6,7,8,9,10,12,15]))
    A = sample(n, k % 4)
    if not isstrong(A):
        continue
    kind, cert = trial(A)
    counts[n,kind] += 1
    if cert is not None:
        print("Exact obstruction of order", n, "arcs", list(zip(*[a.tolist() for a in np.nonzero(A)])),
              "z,p,Mz", cert)
        break
print("Generated",k+1,"graphs; strong trials:",sorted(counts.items()))
```
