```python
import itertools as it
import numpy as np
import sympy as s
from scipy.optimize import linprog

# Certify the *old finite LP* in the three directions needed to conclude
# nesting for every old dictionary pair, without any unrestricted bound.
Q = s.Rational
X = [(-6,0),(0,-3),(-Q(48,7),2),(Q(72,35),Q(3,7)),(-Q(48,7),7),
     (-9,7),(6,7),(-Q(303,49),Q(3,7)),(-Q(36,7),-Q(3,7)),
     (Q(12,7),-Q(1,7)),(Q(9,5),0),(0,7)]
# At u=-303/49 use the original side equation (no rounded coordinates).
X[7] = (X[7][0],-14-7*X[7][0]/3)
X = [tuple(map(s.sympify,x)) for x in X]
T0 = (s.Integer(0),s.Integer(21))
T1 = (Q(1001376,91595),Q(4725,2617))
T2 = (Q(581472,52115),Q(2070,1489))
def normal(a,b):
    return s.factor((a[1]-b[1])/(b[0]-a[0])),s.Integer(1)
def dual(w,contact):
    C = sum(a*b for a,b in zip(w,contact))
    n = len(X)
    rows,bs = [],[]
    for i,(u,v) in enumerate(X):
        row = [0]*(2*n)
        row[2*i:2*i+2] = [u,8*v]
        rows.append(row); bs.append(C-w[0]*u*u-w[1]*v*v)
    for i,j in it.combinations(range(n),2):
        row = [0]*(2*n)
        for k in (0,1):
            row[2*i+k] = X[j][k]-X[i][k]
            row[2*j+k] = -row[2*i+k]
        rows.append(row); bs.append(0)
    M,b = s.Matrix(rows),s.Matrix(bs)
    N,f = np.array(M,float),np.array(bs,float).ravel()
    res = linprog(np.zeros(2*n),A_ub=N,b_ub=f,
                  bounds=(None,None),method='highs-ds')
    print('direction',w,'C',C,'basis guide',res.message,flush=True)
    if not res.success:
        return
    I = np.flatnonzero(abs(N@res.x-f)<1e-8).tolist()
    E = M[I,:]; h = b[I,:]
    U,params = E.gauss_jordan_solve(h)
    # If presolve picked a nonvertex of the tight face, set each free
    # coordinate to a small rational close to the guide's corresponding one.
    repl = {}
    for z in params:
        idx = next(i for i,e in enumerate(U) if e==z)
        repl[z] = Q(float(res.x[idx])).limit_denominator(10**7)
    U = U.subs(repl)
    slacks = b-M*U
    assert min(slacks)>=0
    print(' exact: max weighted moment =',C,'; inequalities =',len(slacks),
          '; smallest positive slack =',min(q for q in slacks if q>0))
    print(' U =',list(zip(U[::2],U[1::2])),flush=True)

for w,pt in [(normal(T0,T1),T1),(normal(T1,T2),T2),((1,0),T2)]:
    dual(w,pt)
print('B<=21 follows from (7-v)(v+3)>=0 and Ev=0 at t=0.')
```
