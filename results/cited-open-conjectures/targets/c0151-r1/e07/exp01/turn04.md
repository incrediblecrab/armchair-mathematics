```python
import sympy as sp
from itertools import combinations

# Resolve the anti-C9 chambers left open in turn 3. Rotate a minimum
# weight to cell 8 and write w = a*1 + u, with u_8 = 0.
a = sp.Symbol("a", nonnegative=True)
u = list(sp.symbols("u0:8", nonnegative=True)) + [0]
w = [a+x for x in u]
pairs = [(0,1), (2,3), (4,5), (6,7)]
cycle = [(i,(i+1)%9) for i in range(9)]
missing = [e for e in cycle if e not in pairs]
H = sp.eye(9)
for i,j in cycle:
    H[i,j] = H[j,i] = 1
P = sp.eye(9)
for i,j in pairs:
    P[i,j] = P[j,i] = 1
R = H-P
# P consists of all-ones blocks. R is bipartite, so after weighting
# its negative energy equals half its squared Frobenius norm.
signs = sp.diag(1,1,-1,1,-1,1,-1,1,-1)
assert signs*R*signs == -R
deficit = (sp.Matrix(w).T*H*sp.Matrix(w))[0] - sum(w)**2/4
upper = sum(w[i]*w[j] for i,j in missing)
loads = [u[i]+u[j] for i,j in pairs]
sos = (a*a + 2*a*sum(u)
       + 3*sum((x-y)**2 for x,y in combinations(loads,2))
       + 8*sum(u[i]*u[j] for i,j in missing))
assert sp.expand(12*deficit - 16*upper - sos) == 0
print("anti-C9: all nonnegative weights certified, no density restriction.")
print("16*(3D/4 - upper) = a^2 + 2a sum(u) + 3 sum_{i<j}(L_i-L_j)^2"
      " + 8 sum_{unmatched cycle edges} u_i u_j")

# A second exact reduction for KG(9,2). The incidence Gram trial has
# slack 16*(3D/4-upper) = 8 sum_v x_v^2 - 4 sum_e w_e^2 - 3n^2.
# If some point is unused, two simple SOS terms suffice for all weights.
E = list(combinations(range(8),2))
U = sp.Matrix([[int(v in e) for v in range(8)] for e in E])
J = sp.ones(len(E))
I = sp.eye(len(E))
H = U*U.T-I
inc = 8*H+4*I-3*J
# 3/4 sum_{i<j}(x_i-x_j)^2 + 2 sum_i(x_i^2-sum_{e through i}w_e^2)
# has a PSD first term and an entrywise nonnegative second term.
L8 = 8*sp.eye(8)-sp.ones(8)
nonneg = 2*(U*U.T-2*I)
assert all(z>=0 for z in nonneg)
assert inc == sp.Rational(3,4)*U*L8*U.T + nonneg
print("KG(9,2): all weights omitting any one ground point certified;"
      " a failure must use all nine.")

# More general exact exclusion on nine points: with x_min=b, Cauchy
# on the other eight yields a scalar sufficient condition. Retain the
# nonnegative weighted incident-pair sum, instead of dropping it.
b,n = sp.symbols("b n", nonnegative=True)
point_term = sp.expand(6*(b*b+(2*n-b)**2/8)-3*n*n)
print("On nine points, incidence slack*16 is at least",
      point_term, "+ 4 sum_{distinct intersecting unordered e,f} w_e w_f.")
```
