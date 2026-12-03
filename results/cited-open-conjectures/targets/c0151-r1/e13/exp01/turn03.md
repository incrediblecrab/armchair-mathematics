```python
import os
for k in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[k] = "1"
import numpy as np
from itertools import combinations
from scipy.optimize import linprog
from pysat.solvers import Solver
from time import monotonic

n = 17
C, I = [], []
for s in range(n):
    for ls in ((4,4,3,3,3), (4,3,4,3,3)):
        block = np.roll(np.repeat(range(5), ls), s)
        near = lambda i,j: min(j-i, n-j+i) <= 2
        C.append([(i,j) for i,j in combinations(range(n),2)
                  if near(i,j) and block[i] != block[j]])
        I.append([(i,j) for i,j in combinations(range(n),2)
                  if not near(i,j) and block[i] == block[j]])
C, I = np.array(C), np.array(I)
E = np.eye(n, dtype=int)
c = E[C].sum(axis=2)
a = E[I].sum(axis=2)
rng = np.random.default_rng(17303)

# If all partitions fail at positive masses, choose the larger internal
# product in each. AM-GM implies that even the nine largest missing
# cross products have geometric mean STRICTLY below that product:
# 27*GM <= 3*C < 13*(I1+I2) <= 26*max(I1,I2).
# Logarithms turn this into a disjunction of homogeneous linear systems.
# Strict failure on a face would persist at nearby positive masses.
def exact_obstruction(h):
    lc, la = c @ h, a @ h
    return np.sort(lc, axis=1)[:,-9:].sum(axis=1) - 9*la.max(axis=1)

for trial in range(50000):
    h = rng.integers(-20,21,n)
    g = exact_obstruction(h)
    if g.max() < 0:
        print("Exact escape from top-nine relaxation:", h.tolist(),
              "max log gap", int(g.max()), flush=True)
        break
else:
    print("No random escape from top-nine relaxation", flush=True)

# Search the disjunction with SAT, lazily blocking infeasible partial
# orientations. A Farkas conflict is used for pruning only after its
# infeasibility is checked with exact rational arithmetic.
import sympy as sp
from scipy.linalg import qr
from collections import Counter

def check_farkas(A, rhs, multipliers):
    ids = np.flatnonzero(multipliers > 1e-8)
    if not len(ids):
        return None
    AA = sp.Matrix(A[ids].T.tolist())
    rr = sp.Matrix([rhs[ids].tolist()])
    H = AA.col_join(rr)
    target = sp.Matrix([0]*n+[-1])
    try:
        sol, params = H.gauss_jordan_solve(target)
    except ValueError:
        return None
    if params.rows:
        sol = sol.xreplace({p:0 for p in params})
    if any(v < 0 for v in sol):
        return None
    return ids[[bool(v) for v in sol]]

start = monotonic()
sat = Solver(name="g4")
for p in range(34):
    sat.add_clause([p+1,-p-1])
# Rotate an index of minimum log-mass to zero; then reflect so h1<=h16.
base = [E[0]-E[j] for j in range(1,n)] + [E[1]-E[16]]
cuts = {(p,b):[tuple(c[p].sum(axis=0)-15*a[p,b])]
        for p in range(34) for b in (0,1)}
hist = Counter()
for it in range(40000):
    if monotonic()-start > 185:
        print("Search time cutoff; no universality inference", it, dict(hist), flush=True)
        break
    if not sat.solve():
        print("EXACT: all orientations eliminated", it, dict(hist), flush=True)
        break
    m = {abs(x):int(x>0) for x in sat.get_model()}
    orient = [m.get(p+1,0) for p in range(34)]
    while True:
        rows, rhs, lits = list(base), [0]*len(base), [0]*len(base)
        for p,b in enumerate(orient):
            lit = (p+1)*(2*b-1)
            rows.append(a[p,1-b]-a[p,b]); rhs.append(0); lits.append(lit)
            for row in cuts[p,b]:
                rows.append(row); rhs.append(-1); lits.append(lit)
        A = np.array(rows, dtype=int)
        rhs = np.array(rhs, dtype=int)
        L = linprog(np.zeros(n), A_ub=A, b_ub=rhs, bounds=(None,None),
                    method="highs")
        if L.status == 2:
            F = linprog(np.ones(len(rhs)), A_eq=np.vstack((A.T,rhs)),
                        b_eq=[0]*n+[-1], bounds=(0,None), method="highs")
            ids = check_farkas(A,rhs,F.x) if F.success else None
            if ids is None:
                raise RuntimeError("unverified LP conflict")
            clause = sorted({-lits[i] for i in ids if lits[i]})
            sat.add_clause(clause)
            hist[len(clause)] += 1
            if it in (0,99,999,9999):
                print("Verified orientation conflicts", it+1, dict(hist), flush=True)
            break
        if not L.success:
            raise RuntimeError(L.message)
        hh = L.x
        order = np.argsort(c @ hh, axis=1)[:,-9:]
        added = 0
        for p,b in enumerate(orient):
            row = c[p,order[p]].sum(axis=0)-9*a[p,b]
            if row @ hh > -0.99999 and tuple(row) not in cuts[p,b]:
                cuts[p,b].append(tuple(row)); added += 1
        if not added:
            for scale in (10,1000,1000000):
                h = np.rint(scale*hh).astype(np.int64)
                g = exact_obstruction(h)
                if g.max() < 0:
                    print("EXACT top-nine escape (integer log masses):",
                          h.tolist(), "max gap", int(g.max()), flush=True)
                    break
            else:
                raise RuntimeError("unverified escape")
            break
    if L.success and not added:
        break
sat.delete()

# For an escape h, test actual partitions on the ray w_i=2^(t*h_i),
# with rational t approximated by taking integer exponent profiles.
# Every reported score/sign here uses unbounded Python integers.
if "h" in globals() and exact_obstruction(h).max() < 0:
    from fractions import Fraction
    import math
    v = [int(x)-int(h.min()) for x in h]
    span = max(v)
    for K in (1,2,4,8,16,32,64,128,256):
        w = [1 << ((K*x+span//2)//span) for x in v]
        cp = [sum(w[i]*w[j] for i,j in cc) for cc in C.tolist()]
        ip = [sum(w[i]*w[j] for i,j in ii) for ii in I.tolist()]
        ratio = max(Fraction(x,y) for x,y in zip(cp,ip))
        score = max(3*x-13*y for x,y in zip(cp,ip))
        print("exponent span", K, "max C/I >= floor(1000*ratio)/1000:",
              (1000*ratio).__floor__(), "strict partition failure", score < 0)
        if score < 0:
            print("integer witness",w,"exact max score",score)
            break
```
