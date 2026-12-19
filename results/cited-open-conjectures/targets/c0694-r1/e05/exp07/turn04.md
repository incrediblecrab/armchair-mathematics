```python
from itertools import combinations
from fractions import Fraction
from math import gcd, lcm
import numpy as np
from scipy.optimize import linprog

# Include the forbidden adjacent/adjacent entry and minimize it. Transposing
# a feasible table preserves all constraints, so symmetrize over the rationals.
size=(1,28,56,14,21,14,28,56,21,1)
sg=(1,-1,1,-1,-1,1,1,-1,1,-1)
u=(14,4,-1,-2,-4,6,0,0,-2,0)  # eigenvalue 8
v=(7,1,1,1,1,-1,-1,-1,-1,-7)  # eigenvalue 4
w=(14,1,-1,-2,2,-2,1,-1,2,14)  # eigenvalue 2
P=[(i,j) for i in range(10) for j in range(i,10)
   if sg[i]==sg[j] and (i==0)==(j==0)]
obj=[int(p==(1,1)) for p in P]
rows=[[int(i==k or j==k) for i,j in P] for k in range(10)]
def pair(a,b,i,j):
    return a[i]*b[j]+(a[j]*b[i] if i!=j else 0)
extras=[
 [pair(u,v,i,j) for i,j in P],
 [pair(u,w,i,j)*int(sg[i]==1) for i,j in P],
 [pair(u,w,i,j)*int(sg[i]==-1) for i,j in P],
 [pair(u,u,i,j)*sg[i] for i,j in P]]
names=("8 vs 4","8 vs 2 even","8 vs 2 odd","8 vs -8")
def exact_bound(ids,verbose=False):
    a=rows+[extras[k] for k in ids]
    b=list(size)+[0]*len(ids)
    s=linprog(obj,A_eq=a,b_eq=b,bounds=(0,None),method="highs-ds")
    assert s.success,s.message
    for limit in (1000,100000,10000000):
        dual=[Fraction(float(z)).limit_denominator(limit) for z in s.eqlin.marginals]
        x=[Fraction(float(z)).limit_denominator(limit) for z in s.x]
        low=sum(c*d for c,d in zip(dual,b))
        if (all(sum(d*f for d,f in zip(dual,col))<=c for c,col in zip(obj,zip(*a)))
            and min(x)>=0 and all(sum(d*f for d,f in zip(x,row))==c for c,row in zip(b,a))
            and low==sum(d*f for d,f in zip(obj,x))):
            break
    else:
        raise ValueError("could not reconstruct exact optimum")
    if verbose:
        den=lcm(*(q.denominator for q in dual))
        y=[int(den*q) for q in dual]
        slack=[den*c-sum(d*f for d,f in zip(y,col)) for c,col in zip(obj,zip(*a))]
        print("dual: denominator",den,"margin multipliers",y[:10],
              "spectral multipliers",list(zip([names[k] for k in ids],y[10:])),
              "rhs",sum(d*f for d,f in zip(y,b)))
        print("strict slacks:",[(p,z) for p,z in zip(P,slack) if z])
    return low
positive=[]
for k in range(5):
    for ids in combinations(range(4),k):
        low=exact_bound(ids)
        print(tuple(names[i] for i in ids),"minimum anchor neighbor overlap",low)
        if low>0: positive.append(ids)
if positive:
    for ids in dict.fromkeys((positive[0],positive[-1])):
        print("certificate for",ids)
        exact_bound(ids,True)
```

