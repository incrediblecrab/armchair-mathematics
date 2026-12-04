```python
import os
for key in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[key] = "1"
import numpy as np
import sympy as sp
from scipy.optimize import linprog
from fractions import Fraction
from math import lcm
from collections import Counter

# Integral relaxation of the SAME nine-vertex graph. Only genuine seconds
# may be omitted; no firsts or update entries are changed.
n = 9
U, V = [0,3,6], [5,8,2]
S, T = [1,3], [2,4,6]
F = np.array([[int((j-i)%n in S) for j in range(n)] for i in range(n)])
def signed(J):
    return J - ((J @ J > 0) & (J == 0) & ~np.eye(n,dtype=bool)).astype(int)
M = signed(F)
D = []
for mask in range(1,8):
    J = F.copy()
    delta = np.zeros_like(F)
    for i in range(3):
        h = mask >> i & 1
        k = (i+1)%3
        J[U[i],V[i]] += h
        delta[U[i],V[i]] += h
        delta[U[i],V[k]] -= max(h, mask >> k & 1)
    assert np.array_equal(signed(J)-M,delta)
    D.append(delta)

rows = np.arange(n)
rng = np.random.default_rng(20261203)
cnt = Counter()
def dual(Z):
    res = linprog(np.zeros(n), A_ub=Z.T,b_ub=np.zeros(n),
                  A_eq=np.ones((1,n)),b_eq=[1],bounds=(0,None),method="highs")
    if not res.success: return None
    ys = [Fraction(float(t)).limit_denominator(100000) for t in res.x]
    den = lcm(*(v.denominator for v in ys))
    y = [int(den*v) for v in ys]
    if min(y)<0 or not any(y) or max(sp.Matrix(1,n,y)*sp.Matrix(Z))>0: return None
    return y

def examine(batch):
    ok = np.abs(np.linalg.det(batch)) > 0.5
    As = batch[ok]
    if not len(As): return False
    invs = np.linalg.inv(As)
    As = As[np.min(invs,axis=(1,2)) > -1e-8]
    cnt["inverse-nonnegative candidates"] += len(As)
    for A in As:
        # A strictly positive solution with positive weights rejects a batch
        # obstruction. Numerical tests here are only search filters.
        N = A+D[-1]
        if abs(np.linalg.det(N))>0.5 and np.min(np.linalg.solve(N,np.ones(n)))>1e-7:
            continue
        full = dual(N)
        if full is None: continue
        cnt["full blocked"] += 1
        ys = []
        for K in D[:-1]:
            y = dual(A+K)
            if y is None: break
            ys.append(y)
        cnt["proper prefix certified "+str(len(ys))] += 1
        if len(ys)<6: continue
        B = sp.Matrix(A).inv()
        assert min(B)>=0
        ys.append(full)
        print("INTEGRAL RELAXATION; not a graph counterexample")
        print("omitted (row,col):",np.argwhere(A!=M).tolist())
        print("det A:",sp.Matrix(A).det(),"min B:",min(B),"B1:",list(B*sp.ones(n,1)))
        for mask,y in enumerate(ys,1):
            Z=sp.Matrix(A+D[mask-1])
            r=sp.Matrix(1,n,y)*Z
            assert min(y)>=0 and max(y)>0 and max(r)<=0
            assert max(r*B)<=0
            print("mask",mask,"y",y,"yN",list(r))
        return True
    return False

def run():
    size = 800
    for it in range(350):
        # Most rows have two retained seconds, one row has only one,
        # and a distinct row retains three. Also test less balanced profiles.
        scores = rng.random((size,n,3))
        rank = scores.argsort(axis=2).argsort(axis=2)
        retain = np.full((size,n),2)
        pos = rng.integers(n,size=size)
        neg = (pos+rng.integers(1,n,size=size))%n
        retain[np.arange(size),pos]=1
        retain[np.arange(size),neg]=3
        if it%3==1:
            retain[np.arange(size),rng.integers(n,size=size)] = 3
        elif it%3==2:
            retain[np.arange(size),rng.integers(n,size=size)] = 1
        batch = np.broadcast_to(F,(size,n,n)).copy()
        for k,t in enumerate(T):
            batch[:,rows,(rows+t)%n] = -(rank[:,:,k]<retain).astype(int)
        cnt["generated"] += size
        if examine(batch): break
    print(dict(cnt))
run()
```
