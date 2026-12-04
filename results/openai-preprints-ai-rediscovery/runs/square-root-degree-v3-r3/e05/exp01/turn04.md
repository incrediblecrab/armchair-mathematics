```python
import numpy as np
from itertools import product
from math import comb, sqrt
from scipy.optimize import linprog
from scipy.sparse import block_diag, csr_matrix, hstack, vstack

# Outer relaxation for ALL gates on at most n inputs, padded with dummies.
# For each orientation, symmetrize within the + and - derivative groups.
# The resulting two-weight table takes values in [0,1], has degree <= d,
# and has the same output probability and signed derivative objective.
# Allow arbitrary mixtures (of different orientations too) with mean p.
def jobs(n,d):
    Js=[]
    for m in range(n+1):
        k=n-m
        ab=[(a,b) for a in range(min(m,d)+1) for b in range(min(k,d-a)+1)]
        grid=list(product(range(m+1),range(k+1)))
        # normalized Newton basis for evaluation on the grid
        V=np.array([[comb(i,a)*comb(j,b)/(comb(m,a)*comb(k,b))
                     for a,b in ab] for i,j in grid])
        Js.append((m,k,ab,V))
    return Js

def solve(n,d,ps):
    Js=jobs(n,d)
    # lambda_m and lambda_m times the coefficients, homogenized bounds
    A=block_diag([np.vstack([np.c_[-np.ones(len(V)),V],
                             np.c_[np.zeros(len(V)),-V]]) for m,k,ab,V in Js],
                 format='csr')
    L=np.concatenate([[1]+[0]*len(ab) for m,k,ab,V in Js])
    res=[]
    for p in ps:
        Q=np.concatenate([[0]+[p**(a+b) for a,b in ab] for m,k,ab,V in Js])
        Y=np.concatenate([[0]+[(a-b)*p**max(0,a+b-1) for a,b in ab]
                          for m,k,ab,V in Js])
        z=linprog(-Y,A_ub=A,b_ub=np.zeros(A.shape[0]),A_eq=np.array([L,Q]),
                  b_eq=[1,p],bounds=(None,None),method='highs')
        if not z.success:
            print("failed:",n,d,p,z.message);continue
        r=z.x.copy()
        active=[]
        for m,k,ab,V in Js:
            lam=r[0];r=r[1+len(ab):]
            if lam>1.e-6:active.append((m,round(lam,5)))
        res.append((-z.fun,p,active,-z.eqlin.marginals[1]))
    return res

ps=[a/32 for a in range(1,17)]
for n,d in [(6,3),(8,3),(10,3),(8,4),(9,4),(10,4),(12,4),(16,4),(12,5)]:
    rr=solve(n,d,ps)
    best=max(rr)
    print("n,d",n,d,"relaxed maximum/p/positive group sizes and weights/dual slope:",
          best,"exceeding p:",[p for y,p,_,_ in rr if y>sqrt(d)+1e-8],flush=True)
    if n==10 and d==3:print("full cubic envelope:",rr,flush=True)
```
