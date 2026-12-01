```python
from math import comb
from functools import cache
from itertools import permutations
import numpy as np
from scipy.optimize import linprog
@cache
def U(r,n,e):
    if not r:return (1,)
    p=[0]*((r-e)//2+1)
    for j in range(r):
        for i in range((r-j-e)//2+1):
            c=(-1)**(r-j-1+i)*comb(r-j-e-i,i)*comb(n,j)
            for k,v in enumerate(U(j,j,0)):p[i+k]+=c*v
    return tuple(p)
for r in range(5,11):
    d=(r-1)//2
    P=np.zeros((r,d+1),dtype=int)
    for s in permutations(range(r)):
        desc=[i for i in range(r-1) if s[i]>s[i+1]]
        if 0 not in desc and all(j>i+1 for i,j in zip(desc,desc[1:])):P[s[0],len(desc)]+=1
    print("r",r,"p0",P[0],"last",P[-1])
    for n,h in [(r+1,r),(3*r,r),(3*r,2*r),(1000,998),(1000,20),(10**7,r)]:
        A=comb(h,r-1);C=comb(n,r-1)
        p=[A*(a-C*b)+C*c for a,b,c in zip(U(r,n,1),U(r-1,r-1,0),U(r-1,h,0))]
        res=linprog(np.zeros(r),A_eq=P.T,b_eq=[v/p[0] for v in p],bounds=(0,None),method='highs')
        print("  pure",n,h,"in cone?",res.success, "coeffs",np.round(res.x,3) if res.success else "-")
```
