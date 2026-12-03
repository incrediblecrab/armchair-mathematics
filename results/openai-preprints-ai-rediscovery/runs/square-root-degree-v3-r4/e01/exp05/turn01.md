```python
from itertools import product
from math import comb, prod
import numpy as np
from scipy.optimize import linprog
from collections import Counter

b = (3,3,3,4)
grid = list(product(*(range(n+1) for n in b)))
lo = [w for w in grid if sum(w)<=6]
def opp(w): return tuple(n-i for n,i in zip(b,w))
def mult(w): return prod(comb(n,i) for n,i in zip(b,w))
def K(n,s,w):
    return sum((-1)**j*comb(s,j)*comb(n-s,w-j)
               for j in range(max(0,w+s-n),min(w,s)+1))
def W(s,w): return prod(K(n,i,j) for n,i,j in zip(b,s,w))
A, rhs = [], []
for k,r in enumerate([0,3,12,10,10,171,624]):
    A.append([mult(w) if sum(w)==k else 0 for w in lo])
    rhs.append(r)
for s in grid:
    if sum(s)>=7 and sum(s)%2:
        row=[W(s,w) for w in lo]
        assert sum(row)%2==0
        A.append(row)
        rhs.append(sum(row)//2)
bounds=[(0,0) if sum(w)==0 else
        (int(w==(1,0,0,0)),)*2 if sum(w)==1 else
        (0,0) if sum(w)<=4 and mult(w)>[0,3,12,10,10][sum(w)] else (0,1)
        for w in lo]
A=np.array(A,dtype=int); rhs=np.array(rhs)
res=linprog(np.zeros(len(lo)),A_eq=A,b_eq=rhs,bounds=bounds,method='highs')
print(A.shape,Counter(sum(w) for w in lo),Counter(bounds),res.message)
if res.success:
    print("fractional coordinates",sum(abs(res.x-np.rint(res.x))>1e-7))
    print("low layers",[(w,round(x,4)) for w,x in zip(lo,res.x) if sum(w)<=4 and x>1e-7])
```
