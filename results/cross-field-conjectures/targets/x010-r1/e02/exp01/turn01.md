```python
import itertools
import numpy as np
import sympy as s
from scipy.optimize import linprog

Q = s.Rational
edges = list(itertools.combinations(range(7), 2))
labels = [f"p{i}" for i in range(7)] + [f"J{i}{j}" for i,j in edges]

def instance(t):
    r, C = 1/t, 1-t
    a, b = Q(1,8), 7*C/48
    L = lambda u: (u, (u-3)/4)
    H = (-C/3, 2*(r-1)/3)
    Y = lambda h: (H[0]+h, H[1]+r*h/4)
    X = [L(u) for u in map(Q, [-1, Q(-3,4), 0, Q(3,4), 1])] + [Y(-a), Y(b)]
    # Raw polygon: conv(X[0], X[4], X[6], X[5]).
    # Physical map: (u,v) -> (u,sqrt(2/r)*v).
    M = s.zeros(17, 28)
    d = s.Matrix([0]*14 + [1,C,r*C/2])
    for i,(u,v) in enumerate(X):
        M[2*i,i], M[2*i+1,i] = -u, -r*v
        M[14,i], M[15,i], M[16,i] = 1, u*u, v*v
    for k,(i,j) in enumerate(edges,7):
        for h in range(2):
            diff = X[i][h]-X[j][h]
            M[2*i+h,k], M[2*j+h,k] = diff, -diff
    # E[v-l(u)]=3/4 and E[u(v-l(u))]=-C/4 force these two masses.
    pu = [(3*w/4)/(v-(u-3)/4)
          for w,(u,v) in zip([b/(a+b),a/(a+b)], X[5:])]
    return X,M,d,pu

def exact_basic(A,d,c):
    res = linprog(c, A_eq=np.array(A,float), b_eq=np.array(d,float).ravel(),
                  bounds=(0,None), method="highs-ds")
    if res.status == 2:
        return None
    if not res.success:
        raise RuntimeError(res.message)
    I = np.flatnonzero(res.x > 1e-10).tolist()
    sol, params = A[:,I].gauss_jordan_solve(d)
    if params.rows:
        raise ArithmeticError("nonbasic support")
    z = s.zeros(A.cols,1)
    for i,val in zip(I,sol):
        z[i] = val
    assert A*z == d and min(z) >= 0
    return z

rates = [Q(2), Q(3,2), Q(5,4), Q(9,8), Q(17,16), Q(33,32),
         Q(5,2), Q(3), Q(4), Q(6), Q(10), Q(20), Q(50), Q(100)]
for r in rates:
    X,M,d,pu = instance(1/r)
    z = exact_basic(M,d,[0]*7+[1]*21)
    if z is not None:
        assert list(z[5:7,0]) == pu
        I = [i for i in range(28) if z[i]]
        print("rho",r,"exact feasible:",",".join(labels[i] for i in I))
        if r == 2:
            print("rho=2 coefficients in that order:",[z[i] for i in I])
    else:
        F = M.T.row_join(-M.T).row_join(-s.eye(28))
        F = F.col_join(d.T.row_join(-d.T).row_join(s.zeros(1,28)))
        w = exact_basic(F,s.Matrix([0]*28+[-1]),[1]*34+[0]*28)
        assert w is not None
        y = w[:17,:]-w[17:34,:]
        assert min(M.T*y) >= 0 and d.dot(y) == -1
        print("rho",r,"exact seven-contact obstruction; y =",list(y))
```
