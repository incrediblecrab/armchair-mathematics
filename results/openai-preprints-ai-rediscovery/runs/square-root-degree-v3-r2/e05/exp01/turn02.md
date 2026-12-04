```python
from math import comb
from itertools import product
import numpy as np
from scipy.optimize import linprog
from scipy.sparse import csr_matrix

def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0

def flaglp(n,b=2):
    sizes=(b,7-b,n-7)
    def splits(t):
        return [(i,j,t-i-j) for i in range(t+1) for j in range(t+1-i)]
    types=[(p,q) for p in splits(b) for q in splits(7-b)
           if all(x+y<=s for x,y,s in zip(p,q,sizes)) and (q[0] or p[1])]
    def rev(t):
        p,q=t
        return ((p[0],q[0],b-p[0]-q[0]),
                (p[1],q[1],7-b-p[1]-q[1]))
    eq=[]
    for i,t in enumerate(types):
        j=types.index(rev(t))
        if i<j:
            row=np.zeros(len(types)); row[i]=1; row[j]=-1; eq.append(row)
    inequalities=[]; rhs=[]
    for k in product(*(range(s+1) for s in sizes)):
        tot=np.prod([C(s,a) for s,a in zip(sizes,k)],dtype=object)
        row=[np.prod([C(s-x-y,a-x) for s,x,y,a in zip(sizes,p,q,k)],dtype=object)/tot
             for p,q in types]
        inequalities.append(row)
        rhs.append(1-int(k[0]==b and k[1]==0))
    res=linprog(-np.ones(len(types)),A_ub=csr_matrix(inequalities),b_ub=rhs,
                A_eq=csr_matrix(eq),b_eq=np.zeros(len(eq)),bounds=(0,None),method="highs")
    return 1-res.fun
# A minimum-active-vertex uniform family of 53 has n<=34:
# if a pair never occurs positive-positive or positive-negative in a pattern,
# merge it; duplicate negatives can be padded back to five.
# Hence choose(n,2) <= 53*(1+2*5).
for n in range(20,35):
    print(n, round(flaglp(n),7),flush=True)
```
