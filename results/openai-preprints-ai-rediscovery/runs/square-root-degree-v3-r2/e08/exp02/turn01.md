```python
from fractions import Fraction as F
from math import comb, factorial
from itertools import product
import numpy as np
from scipy.optimize import linprog

def multinom(b,p,m):
    return comb(b,p)*comb(b-p,m)

# Coefficient of u^i v^j in (1+u+v)^p (1-u+v)^m.
def orbit(p,m,i,j):
    if i+j>p+m: return 0
    return comb(p+m-i,j)*sum((-1)**k*comb(m,k)*comb(p,i-k)
                   for k in range(max(0,i-p),min(i,m)+1))

def costs(b,r):
    return sorted({(i+j*r)/(1 if i%2 else r)
                    for i in range(b+1) for j in range(b+1-i)})

def model(b,r,D):
    A=[(i,j) for i in range(1,b+1,2) for j in range(b+1-i) if i+j*r<=D]
    B=[(i,j) for i in range(0,b+1,2) for j in range(b+1-i)
       if (i or j) and i+j*r<=r*D] # T^2(0)=0
    rows=[]; rhs=[]
    mean=np.zeros(len(A)+len(B)); obj=mean.copy()
    for p in range(b+1):
        for m in range(min(p,b-p)+1):
            t=np.array([orbit(p,m,i,j) for i,j in A]+[0]*len(B))
            v=np.array([0]*len(A)+[orbit(p,m,i,j) for i,j in B])
            wt=multinom(b,p,m)*(2**(b-p-m))*(1+(p!=m))
            mean+=wt*v
            obj+=2*(p-m)*wt*t
            rows.extend([t-v,-t-v,v]); rhs.extend([0,0,1])
    return A,B,np.array(rows),np.array(rhs),mean,obj

caps={3:F(3,2),4:F(55,32),5:F(125,64)}
for b,r in product(range(3,6),map(F,[1,1.5,2])):
    print('b,r',b,r)
    for D in costs(b,r):
        if D<1 or D>=caps[b]**2: continue
        A,B,H,h,m,c=model(b,r,D)
        lp=linprog(-c,A_ub=H,b_ub=h,A_eq=[m],b_eq=[4**b//2],
                   bounds=(None,None),method='highs')
        assert lp.success
        z=F(float(-lp.fun/4**b)).limit_denominator(10000000)
        print(str(D),str(z), 'open' if z*z>D else 'bounded')
```
