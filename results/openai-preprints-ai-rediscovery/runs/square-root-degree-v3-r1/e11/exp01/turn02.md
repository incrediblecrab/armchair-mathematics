```python
from math import comb
from fractions import Fraction as Q
import numpy as np
from scipy.optimize import linprog

# Outer relaxation: a truth table of degree <=d has layer averages in [-1,1].
# Coefficient b_j is an expectation against a positive layer kernel iff its
# first d factorial moments have a positive extension to n exchangeable spins.
def moments(d,j):
    # Probability of k specified pluses after retaining half the bias of
    # exchangeable signs with exactly j pluses among d slots.
    return [sum(Q(comb(k,r)*comb(j,r)*2**r,4**k*comb(d,r))
                for r in range(min(k,j)+1)) for k in range(d+1)]

def pos(d,j,n):
    # Better-conditioned LP: specify the full hypergeometric d-marginal.
    # After noise the target's plus count is Bin(j,3/4)+Bin(d-j,1/4).
    t=np.array([sum(comb(j,h)*comb(d-j,k-h)*3**(d-j-k+2*h)
                    for h in range(max(0,k-d+j),min(j,k)+1))/4**d
                for k in range(d+1)])
    mat=np.array([[comb(s,k)*comb(n-s,d-k)/comb(n,d) for s in range(n+1)]
                  for k in range(d+1)])
    return linprog(np.zeros(n+1),A_eq=mat,b_eq=t,bounds=(0,None),
                   method='highs').success

for d in range(2,17):
    cut=[]
    for j in range(1,d//2+1):
        lo,hi=d,8*d
        while lo+1<hi:
            mid=(lo+hi)//2
            if pos(d,j,mid): lo=mid
            else: hi=mid
        cut.append((lo,j))
    print("d",d,"first loss of positive layer kernel near",min(cut),
          "central last feasible",cut[-1][0])
```
