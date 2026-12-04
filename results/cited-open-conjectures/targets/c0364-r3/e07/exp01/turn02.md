```python
from pathlib import Path
from collections import Counter
from fractions import Fraction
from math import lcm
import json
import numpy as np
from scipy.optimize import linprog
from sympy import ZZ
from sympy.polys.matrices import DomainMatrix

work = Path("/tmp/ktt_rank9_wbj4udg0")
n = 9
def idx(r, k):
    return r*(r+1)//2 + k

interior = [idx(r,k) for r in range(1,n) for k in range(1,r)]
rhombi = []
def rh(a,b,c,d):
    row = np.zeros(idx(n,n)+1, dtype=np.int64)
    for p,sgn in ((a,1),(b,1),(c,-1),(d,-1)):
        row[idx(*p)] += sgn
    rhombi.append(row)

for r in range(1,n):
    for k in range(1,r+1):
        rh((r+1,k),(r,k-1),(r+1,k-1),(r,k))
        rh((r,k),(r+1,k),(r,k-1),(r+1,k+1))
for r in range(n-1):
    for k in range(r+1):
        rh((r+1,k),(r+1,k+1),(r,k),(r+2,k+1))

R = np.array(rhombi)
A = R[:,interior]
assert R.shape == (108,55) and A.shape == (108,28)

def integer_ray(xs):
    fs = [Fraction(float(x)).limit_denominator(10**6) for x in xs]
    q = lcm(*(x.denominator for x in fs))
    return np.array([x.numerator*(q//x.denominator) for x in fs], dtype=object)

def certify(tight):
    # At the centroid of the three base hives, the tangent cone is B d >= 0.
    # Find a direction d and a nonnegative dependence y on the rows of B.
    # The numerical solver only proposes witnesses; all decisions below are exact.
    B = A[list(tight)]
    t, m = B.shape
    sol = linprog(np.r_[np.zeros(m), -np.ones(t)],
                  A_ub=np.column_stack((-B,np.eye(t))), b_ub=np.zeros(t),
                  bounds=[(None,None)]*m+[(0,1)]*t, method="highs-ds")
    assert sol.success, sol.message
    d = integer_ray(sol.x[:m])
    y = integer_ray(-sol.ineqlin.marginals)
    slack = B @ d
    assert min(y) >= 0 and min(slack) >= 0 and all(B.T @ y == 0)
    assert all((u > 0) != (v > 0) for u,v in zip(y,slack)), (tight,d,y)
    # Positive dual entries force those rhombi to be equalities throughout P.
    # Moving a sufficiently small positive distance along d makes every other
    # rhombus strict, so the kernel dimension is attained, not just a bound.
    F = B[np.array([u > 0 for u in y])]
    rank = DomainMatrix.from_list(F.tolist(), ZZ).rank() if len(F) else 0
    return {"tight":tight, "d":d.tolist(), "y":y.tolist(), "dim":m-rank}

patterns = {}
counts = Counter()
examples = {}
with (work/"base3.jsonl").open() as inp:
    for case,line in enumerate(inp):
        l,m,v,hs = json.loads(line)
        X = np.array([[x for row in h for x in row] for h in hs],dtype=np.int64)
        S = X @ R.T
        assert X.shape == (3,55) and S.min() >= 0
        key = tuple(map(int,np.flatnonzero(S.sum(axis=0) == 0)))
        if key not in patterns:
            patterns[key] = certify(key)
        dim = patterns[key]["dim"]
        u,w = (X[1:]-X[0])[:,interior]
        assert u@u and w@w and np.any(u != w)
        base_dim = 1 + int((u@u)*(w@w) > (u@w)**2)
        assert base_dim <= dim
        counts[base_dim,dim] += 1
        examples.setdefault((base_dim,dim),(case,l,m,v))

assert sum(counts.values()) == 2342
with (work/"dimension_certificates.jsonl").open("w") as out:
    for cert in patterns.values():
        print(json.dumps(cert,separators=(",",":")),file=out)
print("Distinct certified tangent patterns:",len(patterns))
print("Counts by (affine dimension of base hives, rational hive dimension):",
      sorted(counts.items()))
for key,example in sorted(examples.items()):
    print(key,"first (zero-based case, lambda, mu, nu):",example)
```
