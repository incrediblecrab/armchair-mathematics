```python
from itertools import combinations, product
from collections import Counter
from fractions import Fraction
import numpy as np
import sympy as sp
from scipy.optimize import linprog

T = 0xe0ecea7f01a8c8f8
w = [sum((1 - 2*((T >> x) & 1)) * (-1)**((x & s).bit_count())
         for x in range(64)) for s in range(64)]
masks = [s for s in range(64) if w[s] and
         not any(t != s and t & s == s and w[t] for t in range(64))]
assert len(masks) == 10 and all(s.bit_count() == 3 for s in masks)
align = [w[1 << i] // 16 for i in range(6)]
assert all(abs(a) == 1 for a in align)
pairs = list(combinations(range(6), 2))
atoms, cols = [], []
for s in masks:
    I = [i for i in range(6) if s >> i & 1]
    for signs in product([-1, 1], repeat=3):
        v = [0]*6
        for i, t in zip(I, signs):
            v[i] = t   # aligned coordinates
        atoms.append((s, tuple(v)))
        cols.append([1, *v, *[v[i]*v[j] for i,j in pairs]])
A = sp.Matrix(cols).T
b = sp.Matrix([1] + [sp.Rational(1,4)]*6 + [0]*15)
# For an aligned signed triple of score z, twice the slack is (z-1)(z-3).
dual = sp.Matrix([3] + [-2]*6 + [1]*15)
slack = list(A.T*dual)
assert b.dot(dual) == 0 and min(slack) == 0
assert all(2*h == (sum(v)-1)*(sum(v)-3) for h,(_,v) in zip(slack,atoms))
face = [i for i,h in enumerate(slack) if h == 0]
F = A[:,face]
assert F*sp.ones(len(face),1) == len(face)*b
print("dual slack counts:", sorted(Counter(slack).items()))
print("affine dimensions (whole hull, exposed face):", A.rank()-1, F.rank()-1)
print("uniform law on all",len(face),"face atoms gives the target")

def feasibility(J):
    B = A[:,J]
    rank = B.rank()
    if B.row_join(b).rank() != rank:
        return "outside affine span", None
    p, params = B.gauss_jordan_solve(b)
    if not params.rows:
        assert B*p == b
        if min(p) < 0:
            return "unique signed solution has negative mass", None
        return "feasible", p
    M = np.array(B, dtype=float)
    rhs = np.array(b, dtype=float).ravel()
    res = linprog(np.zeros(len(J)), A_eq=M, b_eq=rhs, bounds=(0,None), method="highs-ds")
    if res.success:
        K = [i for i,z in enumerate(res.x) if z > 1e-8]
        u, pars = B[:,K].gauss_jordan_solve(b)
        assert not pars.rows
        p = sp.zeros(len(J),1)
        for k,z in zip(K,u):
            p[k] = z
        assert B*p == b and min(p) >= 0
        return "feasible", p
    sep = linprog(np.zeros(B.rows), A_ub=-M.T, b_ub=np.zeros(B.cols),
                  A_eq=rhs[None,:], b_eq=[-1], bounds=(None,None), method="highs-ds")
    assert sep.success
    y = sp.Matrix([sp.Rational(Fraction(float(z)).limit_denominator(100000)) for z in sep.x])
    assert min(B.T*y) >= 0 and b.dot(y) < 0
    return "exact separating inequality", None

for k in range(1,4):
    counts = Counter()
    example = None
    for H in combinations(masks,k):
        J = [i for i in face if atoms[i][0] in H]
        reason, p = feasibility(J)
        counts[reason] += 1
        if p is not None and example is None:
            example = (H, [(atoms[i],z) for i,z in zip(J,p) if z])
    print("mask subsets of size",k,":",dict(counts))
    if example is not None:
        print("minimum-mask law:",example)
        break
else:
    H = (7,25,44,50)
    J = [i for i in face if atoms[i][0] in H]
    assert len(J) == 16 and A[:,J]*sp.ones(16,1) == 16*b
    print("minimum number of maximal masks is four; uniform 16-atom witness on", H)
```
