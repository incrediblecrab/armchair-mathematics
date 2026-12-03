```python
from math import comb
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog

def K(l,j):
    return sum((-1)**i * comb(j,i)*comb(5-j,l-i)
               for i in range(l+1) if i<=j and l-i<=5-j)

hs = np.array([s.bit_count() for s in range(16)])
H = np.array([[(-1)**(s&x).bit_count() for x in range(16)] for s in range(16)])
w = (1-2*((np.arange(65536)[:,None]>>np.arange(16))&1)) @ H
deg = np.max(np.where(w!=0,hs,0),axis=1)
level = np.array([w[:,hs==k].sum(axis=1) for k in range(5)]).T
print("j, heavy parity of majority, minimum flips per light face:")
for j in range(6):
    maj = np.sign(2*(4-2*hs)+5-2*j)
    p = int(maj@H[:,15])
    print(j,p,abs(p)//2)

# Only k+l odd constraints are needed for these upper bounds. By global
# reversal, evaluate the maxima for j=0,1,2 and double the result.
for d in [2,3,5,7,10,11,13]:
    v = np.unique(level[deg<=d//4],axis=0)
    pairs = [(k,l) for k in range(d//4+1) for l in range(6)
             if (k+l)%2 and 4*k+l>d]
    cols = [(j,q) for j in range(3) for q in v]
    obj = [(5-2*j)*q[0]+2*q[1] for j,q in cols]
    A = [[int(j==t) for j,q in cols] for t in range(3)]
    A += [[q[k]*K(l,j) for j,q in cols] for k,l in pairs]
    rhs = [comb(5,j) for j in range(3)] + [0]*len(pairs)
    r = linprog(-np.array(obj),A_eq=A,b_eq=rhs,bounds=(0,None),method="highs")
    y = [F(float(-z)).limit_denominator(10000) for z in r.eqlin.marginals]
    assert all(sum(a*b for a,b in zip(col,y))>=c for col,c in zip(zip(*A),obj))
    raw = 2*sum(comb(5,j)*max((5-2*j)*q[0]+2*q[1] for q in v) for j in range(3))
    print("d",d,"raw",raw,"dual",str(2*sum(a*b for a,b in zip(rhs,y))),
          "face max",[str(a) for a in y[:3]],
          "multipliers",[(p,str(a)) for p,a in zip(pairs,y[3:]) if a])
    if d//4<=2:
        print("heavy profiles q[0..2]:",v[:,:3].tolist())
```
