```python
from itertools import product
from fractions import Fraction
from math import lcm, gcd
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from collections import Counter

m, n = 3, 6
U, V = np.arange(m), np.arange(m, 2*m)
s = lambda i: (i+1) % m
p = lambda i: (i-1) % m

def signed(F):
    S = (F @ F > 0) & (F == 0) & ~np.eye(len(F), dtype=bool)
    return F - S.astype(int)

def cycle_data(F):
    R = (F + F @ F) > 0
    for i in range(m):
        K = np.flatnonzero((F[V[i]] > 0) & ~R[U[i]])
        L = np.flatnonzero((F[:, U[i]] > 0) & ~R[:, V[i]])
        if list(K) != [V[s(i)]] or list(L) != [U[p(i)]]:
            return None
    return 1 + R[U,V].astype(int)

def matrices(F, c):
    M = signed(F)
    out = []
    for mask in range(1,1 << m):
        h = [(mask >> i) & 1 for i in range(m)]
        N, J = M.copy(), F.copy()
        for i in range(m):
            J[U[i], V[i]] += h[i]
            N[U[i], V[i]] += h[i]*c[i]
            N[U[i], V[s(i)]] -= max(h[i], h[s(i)])
        assert np.array_equal(N, signed(J))
        out.append(N)
    return out

def dual(A):
    r = linprog(np.zeros(n), A_ub=A.T, b_ub=np.zeros(n),
                A_eq=np.ones((1,n)), b_eq=[1], bounds=(0,None), method='highs')
    if not r.success:
        assert r.status == 2, r.message
        return None
    fr = [Fraction(float(t)).limit_denominator(100000) for t in r.x]
    d = lcm(*(x.denominator for x in fr))
    y = [int(x*d) for x in fr]
    Y = sp.Matrix(1,n,y)
    assert min(y) >= 0 and max(y) > 0 and max(Y * sp.Matrix(A)) <= 0
    return y

stats, closest, best = Counter(), None, -1
for back in product(range(2),repeat=m):
    for far in product(range(3),repeat=m):
        F = np.zeros((n,n),dtype=int)
        for i in range(m):
            F[U[i],U[s(i)]] = F[V[i],V[s(i)]] = 1
            F[V[s(i)],U[i]] = back[i]
            if far[i] == 1: F[U[i],V[p(i)]] = 1
            if far[i] == 2: F[V[p(i)],U[i]] = 1
        c = cycle_data(F)
        if c is None: continue
        stats["genuine cycles checked"] += 1
        M, batches = signed(F), matrices(F,c)
        for a,b in zip(*np.where(M==-1)):
            for change in (1,2):
                # Twice the relaxed matrix: weaken or omit this one old second.
                # Never alter a gain entry, and do not call the result a graph.
                if (a,b) in zip(U,V): continue
                A = 2*M.copy()
                A[a,b] += change
                S = sp.Matrix(A)
                if S.det() == 0: continue
                B = S.inv()
                if min(B) < 0: continue
                stats["inverse-nonnegative relaxations"] += 1
                certs = []
                for N in batches:
                    Z = A + 2*(N-M)
                    certs.append(dual(Z))
                k = sum(y is not None for y in certs)
                stats["blocked batches "+str(k)] += 1
                if k > best:
                    best, closest = k, (F.tolist(),c.tolist(),(int(a),int(b),change),certs)
print(dict(stats))
print("best (arcs, gains, modified entry in doubled matrix, duals in mask order):", closest)
```
