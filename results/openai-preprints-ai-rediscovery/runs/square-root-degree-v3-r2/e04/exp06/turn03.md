```python
from itertools import product
from math import comb, prod
import numpy as np
from scipy.optimize import linprog

# Pack the rational certificates for a small Lean kernel check.
B = list(product(range(2), range(6), range(4)))
R = [((1+b+j+l)%2, b, j, l) for b,j,l in B]
W = [36*a+25*b+9*j+16*l for a,b,j,l in R]
K = lambda n,k,h: sum((-1)**i*comb(h,i)*comb(n-h,k-i)
                      for i in range(max(0,k-n+h),min(h,k)+1))
V = [[(-1)**(b*h)*K(5,j,t)*K(3,l,u) for a,b,j,l in R] for h,t,u in B]
M = [2*comb(5,t)*comb(3,u) for h,t,u in B]
L = [6+5*(1-2*h)+3*(5-2*t)+4*(3-2*u) for h,t,u in B]
A = np.array(V).T * np.array(M)
c = np.array(L)*np.array(M)
caps = sorted(set(W)|{0,100})
def cert(lo,hi):
    ids=[i for i in range(48) if W[i]>hi]
    r=linprog(-c,A_eq=A[ids] if ids else None,b_eq=[0]*len(ids) if ids else None,
              bounds=(-1,1),method="highs")
    assert r.success
    if r.fun**2>lo*1024**2+0.001: return
    for Q in range(1,33):
        Y=[0]*48
        for i,v in zip(ids,r.eqlin.marginals): Y[i]=round(-v*Q)
        if max(map(abs,Y))>=128: continue
        U=sum(m*abs(Q*z-sum(y*t for y,t in zip(Y,v))) for m,z,v in zip(M,L,V))
        if U**2 <= lo*(1024*Q)**2:
            assert all(y==0 or d>hi for y,d in zip(Y,W))
            return Q,sum((y%256)<<(8*i) for i,y in enumerate(Y)),U
i=0
while i<len(caps):
    last=None
    for j in range(i,len(caps)):
        s=cert(caps[i],caps[j])
        if s is None: break
        last=j,s
    assert last is not None
    j,(q,y,u)=last
    print(caps[i],caps[j+1]-1 if j+1<len(caps) else 'infty',q,hex(y),u)
    i=j+1
```
