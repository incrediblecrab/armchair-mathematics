```python
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def K(n,k,t):
    return sum((-1)**i*comb(t,i)*comb(n-t,k-i)
               for i in range(k+1) if i<=t and k-i<=n-t)

# For bounded real f, average on heavy/light layers, then take its odd part.
# The resulting 15 real variables need only box and forbidden-moment constraints.
cells=[(h,j) for j in range(3) for h in range(5)]
mass=[2*comb(4,h)*comb(5,j) for h,j in cells]
L=[13-4*h-2*j for h,j in cells]
for d in range(1,15):
    pairs=[(k,l) for k in range(5) for l in range(6) if (k+l)%2 and 4*k+l>d]
    B=[[K(4,k,h)*K(5,l,j) for h,j in cells] for k,l in pairs]
    A=[[a*w for a,w in zip(row,mass)] for row in B]
    obj=[w*a for w,a in zip(mass,L)]
    r=linprog(-np.array(obj),A_eq=A,b_eq=np.zeros(len(A)),bounds=(-1,1),method="highs")
    y=[F(float(-z)).limit_denominator(10**6) for z in r.eqlin.marginals]
    x=[F(float(z)).limit_denominator(10**6) for z in r.x]
    assert all(abs(a)<=1 for a in x) and all(sum(a*b for a,b in zip(row,x))==0 for row in A)
    lower=sum(a*b for a,b in zip(x,obj))
    upper=sum(w*abs(a-sum(b*c for b,c in zip(col,y))) for w,a,col in zip(mass,L,zip(*B)))
    assert lower==upper and upper**2<=d*512**2
    print(d,"sharp bounded-real numerator",str(upper), "dual",
          {p:str(a) for p,a in zip(pairs,y) if a})
```
