```python
import numpy as np
import sympy as sp
from scipy.optimize import linprog

# Certify the d=27 maximal-common-pin minimax on both sides by rational arithmetic.
n, eye = 9, sp.eye(9)
J = eye[:, ::-1]
A, D = sp.zeros(n), sp.zeros(n)
for j in range(n-1):
    q, level = j+1, 3
    while q % 3 == 0:
        q //= 3
        level *= 3
    A[j+1,j] = sp.Rational(1 if q % 3 == 1 else -1, 2**level)
for i in range(4,9):
    for j in range(5):
        D[i,j] = sp.Rational(1,5)

C = sp.zeros(n)
for j in range(n-1):
    C[:,j+1] = A*C[:,j]/A[j+1,j] - 2*D[:,j+1]
C = (C-J*(C+2*D).T*J)/2
assert A*C == (C+2*D)*A and C+2*D == -J*C.T*J
# After grading, real conjugation and signed reversal averaging, the
# minimization is precisely ||C + sum x_i M_i||, with odd powers only.
M, piv = [], []
for k in (1,3,5,7):
    N = A**k
    scale = max(abs(a) for a in N)
    N = N/scale
    M.append(N)
    piv.append(next((i,j) for i in range(n) for j in range(n) if abs(N[i,j]) == 1))
O, Ms = np.array(C,float), np.array([np.array(N,float) for N in M])
cuts, rows, vals = [], [], []
def cut(l,r):
    cuts.append((l.copy(),r.copy()))
    rows.append(np.r_[np.einsum('i,kij,j->k',l,Ms,r),-1])
    vals.append(-(l@O@r))
for i,j in piv:
    for sgn in (1,-1):
        cut(sgn*np.eye(n)[i],np.eye(n)[j])
best, bestx = np.inf, None
for iteration in range(200):
    lp = linprog([0]*4+[1],A_ub=rows,b_ub=vals,bounds=[(None,None)]*5,
                 options={'dual_feasibility_tolerance':1e-9,'primal_feasibility_tolerance':1e-9},
                 method='highs')
    assert lp.success, lp.message
    x = lp.x[:4]
    l,s,r = np.linalg.svd(O + np.einsum('i,ijk->jk',x,Ms))
    if s[0] < best:
        best, bestx = s[0], x.copy()
    if best-lp.fun < 2e-8:
        break
    cut(l[:,0],r[0,:])

den = 10**12
def rat(x):
    return sp.Rational(round(float(x)*den),den)
def unit(v):
    u = sp.Matrix([sp.Rational(int(float(a)*den),den+2) for a in v])
    assert u.dot(u) <= 1
    return u
def pair(P,Q):
    return sum(a*b for a,b in zip(P,Q))

# Certify an upper bound by Sylvester's criterion, with no numerical eigensolver.
X = C + sum((rat(x)*N for x,N in zip(bestx,M)),sp.zeros(n))
hi = sp.Rational(28660381,10**6)
G = hi**2*eye-X.T*X
assert all(G[:k,:k].det() > 0 for k in range(1,n+1))

# Exact trace-class dual. Each rational rank-one cut has nuclear norm <=1.
# Remove the four moment errors by single-entry corrections on disjoint diagonals.
Y, budget = sp.zeros(n), sp.S.Zero
for (l,r),a in zip(cuts,-lp.ineqlin.marginals):
    w = max(rat(a),sp.S.Zero)
    if w:
        Y += w*unit(l)*unit(r).T
        budget += w
for N,(i,j) in zip(M,piv):
    t = pair(Y,N)/N[i,j]
    Y[i,j] -= t
    budget += abs(t)
assert all(pair(Y,N)==0 for N in M)
lb = pair(Y,C)/budget
lo = sp.Rational(28660323,10**6)
assert lb > lo
print("d=27: rationally certified",lo,"< optimum <",hi,
      "; raw exact dual ratio approximately",float(lb),
      "; primal/dual discovery LPs",iteration+1)
print("primal coefficients:",[rat(x) for x in bestx])
```
