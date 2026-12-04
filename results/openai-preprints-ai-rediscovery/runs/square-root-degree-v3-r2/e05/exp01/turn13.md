```python
from math import comb
from fractions import Fraction
from itertools import product
from collections import Counter

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def cap(b):
    if b==0:return 1
    bias=Fraction(7**7,b**b*(7-b)**(7-b))
    # For b=1 every pair conflicts on a singleton positive,
    # and each row's six negatives cover at most six other rows.
    return min(int(bias),13) if b==1 else int(bias)

caps=[cap(b) for b in range(4)]
print("caps",caps)
R=[]
for z,v,e in product(*(range(1+m) for m in caps[:3])):
    for s in range(117,121):
        t=s-4*z-3*v-2*e
        if not 0<=t<=caps[3]:continue
        M=(z,v,e,t)
        if s-117>=min(4-b for b,m in enumerate(M) if m):continue
        if 3*z+2*v+e>=53:continue
        # A witness using the second orientation alone needs more than
        # half the cube flipped: otherwise the first orientation is no worse.
        if sum(M)<=64:continue
        budget=-63*z-12*v+7*e+6*t
        n=7
        while C(n+1,2)*(s-116)<=budget:n+=1
        if C(n,2)*(s-116)>budget:continue
        if all(sum(m*C(n-7,j-b) for b,m in enumerate(M))<=C(n,j) for j in range(n+1)):
            R.append((n,M))
print("profiles at max arity",len(R),Counter(n for n,M in R))
print("e range",sorted(Counter(M[2] for n,M in R).items()))
print("sample",R[:12],R[-6:])
# Tests beyond global layers: count the actual *integral* number of
# patterns on each side of the partition for a marked member. If the
# mark has b positives, all competing patterns either hit one of these
# positives negatively or use one of the 7-b negatives positively.
# More generally condition on the complete group of its positives; for
# each competing row count its positive and negative overlap with the mark.
# This LP is tiny and does not assume either group in the family symmetric.
from functools import lru_cache
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def matrices(n,r,active):
    T=[(b,i,h) for b in active for i in range(b+1) for h in range(8-b) if i+h<=r]
    E=np.array([[int(b==c) for b,i,h in T] for c in active])
    W=[];K=[]
    for j,k in product(range(r+1),range(n-r+1)):
        W.append([C(r-i-h,j-i)*C(n-r-7+i+h,k-b+i) for b,i,h in T])
        K.append(C(r,j)*C(n-r,k))
    bounds=[(1,1) if b==r and i==r else (0,0) if b<r and i==b and h==0 and b==0 and r==0 else (0,None)
            for b,i,h in T]
    # A (b=r,i=r,h=0) row has exactly the marked positive set, so is unique.
    return E,np.array(W)/np.array(K)[:,None],bounds

def ok(n,M):
    active=tuple(b for b,m in enumerate(M) if m)
    for r in active:
        E,W,B=matrices(n,r,active)
        res=linprog(np.zeros(E.shape[1]),A_eq=E,b_eq=[M[b] for b in active],A_ub=W,
                    b_ub=np.ones(len(W)),bounds=B,method="highs")
        if not res.success:return False
    return True

R2=[(n,M) for n,M in R if ok(n,M)]
print("marked positive-set LP",len(R2),Counter(n for n,M in R2))
print("examples",R2[:10])
```
