```python
from fractions import Fraction
from itertools import product
from collections import Counter

import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Strengthen the singleton-pair test: require BOTH insertions to fail at
# EVERY missing pair, with the same inverse and the same one-entry defect.
# Nearly complete circulants have just the antipodal matching missing.
def signed(F, support):
    S = set(support)
    A = {i: F[i] & S for i in support}
    R = {i: A[i].union(*(A[j] for j in A[i])) for i in support}
    return R, sp.Matrix([[1 if j in A[i] else -1 if j in R[i] else 0
                          for j in support] for i in support])

def singleton_op(F, R, u, v):
    K = F[v] - R[u]
    L = {i for i in range(len(F)) if u in F[i] and v not in R[i]}
    if len(K) == len(L) == 1:
        return u, v, next(iter(K)), next(iter(L)), 1 + int(v in R[u])

def exact_dual_or_primal(N):
    n = N.rows
    A = np.array(N.tolist(), dtype=float)
    def rational(x):
        return sp.Matrix([sp.Rational(Fraction(float(t)).limit_denominator(10**7))
                          for t in x])
    res = linprog(np.zeros(n), A_ub=A.T, b_ub=np.zeros(n),
                  A_eq=np.ones((1,n)), b_eq=[1], bounds=(0,None), method="highs")
    if res.success:
        y = rational(res.x)
        assert min(y) >= 0 and sum(y) > 0 and max(y.T*N) <= 0
        return "dual", y
    res = linprog(np.ones(n), A_ub=-A, b_ub=-np.ones(n),
                  bounds=(1,None), method="highs")
    assert res.success
    x = rational(res.x)
    assert min(x) > 0 and min(N*x) > 0
    return "primal", x

def altered(F, support, j, m):
    _, N = signed(F, support)
    N = m*N
    if 0 in support and j in support:
        a,b = support.index(0),support.index(j)
        if N[a,b] == -m:
            N[a,b] += 1
    return N

saturated = []
best = {}
for n in (8,10,12,14,16):
    V = tuple(range(n))
    q = n//2
    for signs in product((1,-1), repeat=q-2):
        A = {1} | {(s*i)%n for i,s in enumerate(signs,2)}
        F = [{(a+i)%n for a in A} for i in V]
        R,M0 = signed(F,V)
        if len(R[0]) != n-2:
            continue
        ops = [singleton_op(F,R,u,(u+q)%n) for u in V]
        if None in ops:
            continue
        # The defect is on the reverse of a genuine arc: it remains a
        # second-neighbor coefficient after every possible insertion.
        for j in sorted((R[0]-F[0]) - {q}):
            M1 = M0.copy()
            M1[0,j] += 1
            try:
                B1 = M1.inv(method="DM")
            except sp.matrices.exceptions.NonInvertibleMatrixError:
                continue
            assert M0*sp.ones(n,1) == sp.zeros(n,1)
            assert sp.ones(1,n)*M0 == sp.zeros(1,n)
            for m in (1, 2, 64):
                B = B1 + (m-1)*sp.ones(n)
                if min(B) < 0:
                    continue
                M = altered(F,V,j,m)
                assert M*B == m*sp.eye(n)
                failures = []
                for u,v,k,l,c in ops:
                    G = [s.copy() for s in F]
                    G[u].add(v)
                    N = altered(G,V,j,m)
                    delta = sp.zeros(n)
                    delta[u,v],delta[u,k],delta[l,v] = c,-1,-1
                    assert N == M + m*delta
                    D = (1-B[k,u])*(1-B[v,l])+B[v,u]*(c-B[k,l])
                    y = ((1-B[k,u])*B[v,:]+B[v,u]*B[k,:]).T
                    assert y.T*N == m*D*sp.eye(n)[v,:]
                    if min(y)>=0 and sum(y)>0 and D<=0:
                        tag = "dual"
                    else:
                        tag,y = exact_dual_or_primal(N)
                    if tag=="dual":
                        failures.append((u,v,D,tuple(y)))
                key = (n,m)
                best[key] = max(best.get(key,0),len(failures))
                if len(failures)==n:
                    record = (n,sorted(A),j,m,min(B),failures,F)
                    saturated.append(record)
                    print("fully saturated:",record[:5],"; D's:",
                          [f[2] for f in failures],flush=True)
                    break
            if saturated:
                break
        if saturated:
            break
    if saturated:
        break
print("best certified failing orientations (out of n):",best)

if saturated:
    n,A,j,m,_,failures,F = saturated[0]
    V = tuple(range(n))
    print("full insertion duals:", failures)
    if n <= 10:
        # Distinguish saturation from the stronger demand that no proper
        # induced support obstruct, with exact seconds recomputed after deletion.
        graphs = [("base",F)]
        for u,v,_,_ in failures:
            G = [t.copy() for t in F]
            G[u].add(v)
            graphs.append(((u,v),G))
        for name,G in graphs:
            counts = Counter()
            first_bad = None
            for mask in range(1,2**n-1):
                support = tuple(i for i in V if (mask>>i)&1)
                N = altered(G,support,j,m)
                tag,y = exact_dual_or_primal(N)
                counts[tag] += 1
                if tag == "primal" and first_bad is None:
                    first_bad = (support,tuple(y))
            print(name, dict(counts),"first proper obstruction:",first_bad,flush=True)
```
