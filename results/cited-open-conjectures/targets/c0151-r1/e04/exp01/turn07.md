```python
from itertools import product
from fractions import Fraction as F
import numpy as np
import sympy as sp

E = [(0,1),(0,4),(1,2),(2,3),(2,5),(3,6),(4,5),(5,6)]
w = np.array([4,4,5,1,2,8,5,1], dtype=np.int64)
B = np.array([[int(set(e).isdisjoint(f)) for f in E] for e in E])
V = 3*w + np.eye(8,dtype=np.int64)
N = int(V[0].sum())
assert all(V.sum(axis=1) == N)
print("Simplex: vertices (3w+e_i)/91. Minimum degree slack numerator:",
      int((V@(9*B-4)).min()), "minimum mixed density slack numerator:",
      int((V@(27*B-16)@V.T).min()))

# Give a split-cell obstruction throughout this simplex. Rounding each cell
# independently to a part according to its assigned proportions preserves M
# in expectation, so splitting cannot improve the minimum internal edge mass.
ii,jj = np.triu_indices(8,1)
mins = []
for c in product(range(3),repeat=8):
    if c[0] or any(c[h] > 1+max(c[:h]) for h in range(1,8)):
        continue
    c = np.array(c)
    mins.append(int((w[ii]*w[jj]*B[ii,jj]*(c[ii]==c[jj])).sum()))
assert min(mins) == 9
# x >= 3w/91 componentwise. For part masses p, 7M-X equals
# 6M + (sum(p_h^2) + density - 1)/2.
density_lb = F(16,27) + F(int((V@(27*B-16)@V.T).min()),27*N*N)
split_score_lb = 6*F(9*min(mins),N*N) + density_lb/2 - F(1,3)
print("Cell assignments tested:",len(mins), "min M(w):",min(mins),
      "simplex density lower bound:",density_lb,
      "uniform lower bound on 7M-X including fractional splits:",split_score_lb)
assert split_score_lb > 0

# Every rational weight in the simplex is coordinatewise dominated by cap/91.
# After clearing denominators the corresponding blow-up is an induced subgraph
# of the dominating blow-up. Positive eigenvalue interlacing bounds all its s+.
cap = 3*w + 1
q = (sp.Matrix(B.tolist()) * sp.diag(*map(int,cap))).charpoly().as_poly()
intervals = q.intervals(eps=sp.Rational(1,100))
pos = [(a,b,m) for (a,b),m in intervals if a>0]
assert sum(m for (a,b),m in intervals) == 8 and all(a*b>0 for (a,b),m in intervals)
# Round root upper endpoints upwards to tenths for a short certificate.
upper = [(sp.ceiling(10*b)/10,m) for a,b,m in pos]
ub = sum(m*b**2 for b,m in upper)
print("Dominating integer cell sizes:",cap.tolist(),"quotient polynomial:",q.as_expr())
print("All root isolators with multiplicities:",intervals)
print("Positive root upper endpoints in tenths:",upper)
print("Whole-simplex spectral upper bound:",ub/N**2,"target:",F(4,9),
      "strict exclusion:",9*ub < 4*N*N)
```
