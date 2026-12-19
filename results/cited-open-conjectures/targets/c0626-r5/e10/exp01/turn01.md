```python
import numpy as np
from math import comb
from scipy.optimize import linprog, milp, Bounds, LinearConstraint

n, Q = 14, 3**7
types = [(a, b) for a in range(n+1) for b in range(a, n-a+1)]
m = len(types)-1
K = np.empty((m+1, m+1), dtype=np.int64)
for j, (a,b) in enumerate(types):
    # Coefficients in Z[z]/(z^3-1), with z later evaluated at a cube root.
    P = np.zeros((15,15,3), dtype=np.int64)
    P[0,0,0] = 1
    for s in [0]*(14-a-b) + [1]*a + [2]*b:
        R = P.copy()
        R[1:,:,:] += np.roll(P[:-1,:,:], s, axis=2)
        R[:,1:,:] += np.roll(P[:,:-1,:], 2*s, axis=2)
        P = R
    for i, (u,v) in enumerate(types):
        c0,c1,c2 = map(int,P[u,v])
        K[i,j] = c0 if j == 0 else 2*c0-c1-c2

# Each nonzero variable counts lines {x,-x} of one unordered composition.
muls = np.array([2 if a == b != 0 else 1 for a,b in types])
T = K.copy()
T = np.diag(2//muls) @ T
assert np.array_equal(T @ T, (4*3**14)*np.eye(m+1,dtype=np.int64))
E = np.column_stack((K[:,1:], -Q*np.diag(muls)[:,1:]))
rhs = -K[:,0].copy()
rhs[0] += Q
E = np.vstack((E, np.r_[np.ones(m,int),np.zeros(m,int)],
                 np.r_[np.zeros(m,int),np.ones(m,int)]))
rhs = np.r_[rhs,(Q-1)//2,(Q-1)//2]
cap = np.array([min((Q-1)//2, comb(14,a)*comb(14-a,b)//int(d))
                for (a,b),d in zip(types[1:],muls[1:])])
hi = np.tile(cap,2)
for i,(a,b) in enumerate(types[1:]):
    if {a+2*b, b+2*a} & {14,15}:
        hi[i] = 0

def witness(x, upper):
    if x is None:
        return False
    w = np.rint(x).astype(np.int64)
    if not (np.all(w>=0) and np.all(w<=upper) and np.array_equal(E@w,rhs)):
        return False
    for label, h in [('primal',w[:m]),('dual',w[m:])]:
        print(label, [(a,b,int(v)) for (a,b),v in zip(types[1:],h) if v])
    return True

lp = linprog(np.zeros(2*m), A_eq=E, b_eq=rhs, bounds=list(zip(np.zeros(2*m),hi)),
             method='highs')
print('composition orbits incl zero:',m+1,'allowed nonzero primal orbits:',sum(hi[:m]>0),
      'LP:',lp.message,flush=True)
if lp.success and not witness(lp.x,hi):
    for name,pred,timeout in [
        ('diagonal', lambda a,b:a==b, 5),
        ('sum divisible by three', lambda a,b:(a-b)%3==0, 25),
        ('unrestricted', lambda a,b:True, 145)]:
        upper = hi.copy()
        for i,(a,b) in enumerate(types[1:]):
            if not pred(a,b):
                upper[i] = 0
        res = milp(np.zeros(2*m), integrality=np.ones(2*m),
                   bounds=Bounds(np.zeros(2*m),upper),
                   constraints=LinearConstraint(E,rhs,rhs),
                   options={'time_limit':timeout,'mip_rel_gap':0})
        print(name,res.message,flush=True)
        if witness(res.x,upper):
            print('Integral MacWilliams feasibility verified exactly.')
            break
```
