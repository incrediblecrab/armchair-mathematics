```python
from fractions import Fraction as F
from math import comb
from scipy.optimize import linprog
import numpy as np

def exact_opt(n,d,k):
    m=n-k
    cells=[(i,j) for i in range(m+1) for j in range(k+1)]
    cols=[(a,b) for a,b in cells if a+b<=d]
    A=[[F(comb(i,a)*comb(j,b),comb(m,a)*comb(k,b)) for a,b in cols] for i,j in cells]
    U=[F(1,4**(a+b)) for a,b in cols]
    W=[4*(a-b)*u for (a,b),u in zip(cols,U)]
    H=np.array(A,dtype=float)
    r=linprog(-np.array(W,dtype=float),A_ub=np.vstack((H,-H)),
              b_ub=np.r_[np.ones(len(A)),np.zeros(len(A))],
              A_eq=np.array([U],dtype=float),b_eq=[0.25],bounds=(None,None))
    assert r.success
    h=len(A)
    v=r.ineqlin.marginals[h:]-r.ineqlin.marginals[:h]
    t=-r.eqlin.marginals[0]
    dot=lambda a,b: sum(x*y for x,y in zip(a,b))
    for D in (100,1000,10000,100000,1000000,10000000):
        rat=lambda z: F(float(z)).limit_denominator(D)
        y=list(map(rat,v)); q=rat(t); x=list(map(rat,r.x))
        if not all(dot(y,col)+q*u==w for col,u,w in zip(zip(*A),U,W)):
            continue
        B=sum(max(z,0) for z in y)+q/4
        if not (dot(x,U)==F(1,4) and all(0<=dot(x,row)<=1 for row in A)
                and dot(x,W)==B):
            continue
        assert B>=0 and B*B<d
        return B,(B*4**(d-1))//1
    raise AssertionError((n,d,k,"failed exact reconstruction"))

for n,d in [(10,3),(9,4)]:
    bounds=[exact_opt(n,d,k) for k in range(n+1)]
    print((n,d),"exact LP maxima by k:",", ".join(str(b) for b,_ in bounds))
    print("integer bounds on 4^(d-1) times signed gain:",[int(v) for _,v in bounds])
```
