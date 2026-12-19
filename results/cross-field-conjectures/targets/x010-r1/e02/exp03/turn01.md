```python
import itertools
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q, R = s.Rational, s.sqrt(17)
h = lambda u: (u + 9)/6
l = lambda u: (u - 7)/2
X = [(u, l(u)) for u in (Q(2,3), Q(17,3))]
X += [(u, h(u)) for u in (Q(-11,3), Q(0), Q(28,3), (3-3*R)/4, (3+3*R)/4)]
A, W = Q(207,13), Q(51,13)

def system(X):
    n = len(X)
    edges = list(itertools.combinations(range(n), 2))
    names = [('p', i) for i in range(n)] + edges
    M = s.zeros(2*n+3, len(names))
    for i, (u,w) in enumerate(X):
        M[2*i,i], M[2*i+1,i] = -u, -3*w
        M[-3,i], M[-2,i], M[-1,i] = 1, u*u, w*w
    for k,(i,j) in enumerate(edges,n):
        for d in (0,1):
            M[2*i+d,k] = X[i][d]-X[j][d]
            M[2*j+d,k] = -M[2*i+d,k]
    return M, s.Matrix([0]*(2*n)+[1,A,W]), names

def clean(x):
    return s.expand(s.radsimp(x))

def exact_cone(M,b,c=None):
    f = lambda H: np.asarray(H.evalf(16), dtype=float)
    ans = linprog(np.ones(M.cols) if c is None else c,
                  A_eq=f(M), b_eq=f(b).ravel(), bounds=(0,None), method='highs-ds')
    if ans.status == 2:
        return None
    assert ans.success, ans.message
    I = np.flatnonzero(ans.x > 1e-9).tolist()
    D = M[:,I].row_join(b).to_DM(extension=True).to_field()
    E, piv = D.rref()
    assert tuple(piv) == tuple(range(len(I))), piv
    vals = E.to_Matrix()[:len(I),-1]
    z = s.zeros(M.cols,1)
    for i,v in zip(I,vals):
        z[i] = clean(v)
        assert s.sign(z[i]) == 1, z[i]
    assert all(clean(v)==0 for v in M*z-b)
    return z

path = [(-3,1),(1,-3),(5,-1),(9,3)]
M,b,names = system(path)
z = s.Matrix([Q(57,104),Q(27,104),Q(9,104),Q(11,104)] +
             [Q(171,416),0,0,Q(9,26),0,Q(99,416)])
assert M*z == b
print("Four-state path: verified both targets and all eight force rows.")
u,w = s.symbols('u w')
print("Rail slack:", s.expand(12*(w-l(u))*(h(u)-w)))
print("Sites (zero-based):", X)
t0,t1 = (15-X[i][0] for i in (0,1))
print("Forced lower masses:", s.Matrix([[t0,t1],[t0*t0,t1*t1]]).inv()*s.Matrix([Q(9,2),Q(774,13)]))

M,b,names = system(X)
c = [1+10*int(i>=5) for i in range(7)] + [1+10*int(j>=5) for i,j in names[7:]]
z = exact_cone(M,b,c)
if z is not None:
    print("FEASIBLE, exact all-pairs witness:", [(k,v) for k,v in zip(names,z) if v])
else:
    m,n = M.shape
    F = M.T.row_join(-M.T).row_join(-s.eye(n))
    F = F.col_join(b.T.row_join(-b.T).row_join(s.zeros(1,n)))
    q = exact_cone(F, s.Matrix([0]*n+[-1]), np.r_[np.ones(2*m),np.zeros(n)])
    assert q is not None
    y = (q[:m,:]-q[m:2*m,:]).applyfunc(clean)
    slacks = (M.T*y).applyfunc(clean)
    assert clean(b.dot(y))==-1 and all(s.sign(v) in (0,1) for v in slacks)
    print("INFEASIBLE. Farkas row (site force pairs, then normalization,A,W):", list(y))
    print("Nonzero column slacks:", [(k,v) for k,v in zip(names,slacks) if v])
```
