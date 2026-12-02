```python
# Seek a shorter exact full-family certificate: instead of subdividing
# cones, multiply the valid quadratic margins by nonnegative linear forms.
# A polynomial with nonnegative monomial coefficients is nonnegative on
# an order cone in its five successive-difference coordinates.
from itertools import permutations, combinations, combinations_with_replacement
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def margins(a):
    N = sum(a)
    e = sum(a[i]*a[(i+1)%5] for i in range(5))
    h = sum(a[i]*a[(i+2)%5] for i in range(5))
    L = 400*(N*N-4*e)
    out = [L-75*sum(v*v for v in a)-15*e-96*h]
    for k in range(5):
        A,B,u,t,v = a[k:]+a[:k]
        d = L-1200*u*v-300*t*(A+B+u+v)
        out.extend((d,d-400*(A+u-B-v)**2))
    return out

pairs = list(combinations_with_replacement(range(5),2))
triples = list(combinations_with_replacement(range(5),3))
def check(p):
    T = [tuple(int(j in p[:k]) for j in range(5)) for k in range(1,6)]
    Q = np.empty((len(pairs),11),dtype=np.int64)
    for k,(i,j) in enumerate(pairs):
        q = np.array(margins(T[i]))
        Q[k] = q if i==j else (np.array(margins(tuple(x+y for x,y in zip(T[i],T[j]))))
                                 -q-np.array(margins(T[j])))
    single = np.flatnonzero(Q.min(axis=0)>=0)
    if len(single):
        return "quadratic margin",int(single[0])
    C = np.zeros((len(triples),55),dtype=np.int64)
    for k,(i,j) in enumerate(pairs):
        for h in range(5):
            C[triples.index(tuple(sorted((i,j,h)))),11*h:11*h+11] += Q[k]
    # The coefficient of z4*M0 is fixed to 1, hence at least one of the
    # margins actually has positive weight whenever all cycle cells exist.
    base = C[:,44]
    for j in range(1,11):
        col = sum(C[:,11*h+j] for h in range(4))
        for d in range(1,17):
            for n in range(1,17):
                if (d*base+n*col).min()>=0:
                    return "z4*M0 + k*(z0+z1+z2+z3)*Mj",j,str(F(n,d))
    def attempt(ids):
        mat = C[:,ids]
        ans = linprog(np.ones(len(ids)), A_ub=-mat, b_ub=base,
                      bounds=(0,None),method="highs")
        if not ans.success:
            return
        w = [F(float(z)).limit_denominator(10**7) for z in ans.x]
        if min(w)<0 or any(y+sum(int(c)*v for c,v in zip(row,w))<0
                            for y,row in zip(map(int,base),mat)):
            return
        return [(int(i//11),int(i%11),str(v)) for i,v in zip(ids,w) if v]
    for size in (1,2):
        for jj in combinations(range(1,11),size):
            weights = attempt([11*h+j for h in range(4) for j in jj])
            if weights is not None:
                return "z4*M0 plus terms (difference,margin,weight)",weights
    weights = attempt([i for i in range(55) if i!=44])
    if weights is not None:
        return "z4*M0 plus terms (difference,margin,weight)",weights
    return "retain the verified subdivision",None

for p in permutations(range(5)):
    if p[0]==0 and p[1] in (1,2):
        print(''.join(map(str,p)),*check(p),flush=True)
```
