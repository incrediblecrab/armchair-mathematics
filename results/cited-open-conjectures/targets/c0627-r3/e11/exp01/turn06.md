```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

from functools import lru_cache
from itertools import permutations, product, combinations_with_replacement
from math import comb, factorial
import numpy as np
from scipy.optimize import linprog

# Independently build character traces by counting choices with dot product
# exactly 0,1,2 mod 3. No Eisenstein-number recurrence or complex arithmetic.
@lru_cache(None)
def hist(c):
    m=sum(c)
    A=np.zeros((m+1,m+1,3),np.int64)
    A[0,0,0]=1
    for t in range(3):
        for _ in range(c[t]):
            old=A.copy()
            A[1:]+=np.roll(old[:-1],t,axis=2)
            A[:,1:]+=np.roll(old[:,:-1],2*t,axis=2)
    return A

def lower_bound(r,s):
    m=(21+2*r-s)//2
    U=[(0,)] if s==1 else [(0,0,0),(0,0,1),(0,1,2)]
    T=[(3**r-1)//2] if s==1 else [(3**(r-2)-1)//2,3**(r-1),3**(r-2)]
    C=[(m-i-j,i,j) for i in range(m+1) for j in range(m+1-i)]
    H=[(h,c) for h,u in enumerate(U) for c in C
       if (h!=0 or c[1]<=c[2]) and (h!=2 or c[0]>=c[1]>=c[2])
       and all(2*c[t]+u.count(t)<=2*m+s-3 for t in range(3))]
    G=np.array([h for h,c in H])
    E=(G==np.arange(len(U))[:,None]).astype(int)
    B=[]; M=[]; low=[]; obj=[]
    for b in combinations_with_replacement(range(3),s):
        neg=tuple(sorted(-t%3 for t in b))
        ph=[[sum(x*y for x,y in zip(b,p))%3 for p in permutations(u)] for u in U]
        for _,i,j in C:
            if (sum(b)+i+2*j)%3 or (b,i,j)>(neg,j,i): continue
            weight=sum(t!=0 for t in b)+i+j
            if weight==0: continue
            # Include each ordered binary singleton tuple and each sign once.
            def indexed(bb,ii,jj):
                return len(set(permutations(bb)))*2**ii if 2 not in bb and sum(bb)+ii+2*jj==21 else 0
            obj.append(indexed(b,i,j)+(indexed(neg,j,i) if (b,i,j)!=(neg,j,i) else 0))
            base=comb(m,i)*comb(m-i,j)
            B.append(factorial(s)*base)
            low.append(weight<=3)
            row=[]
            for h,c in H:
                counts=hist(c)[i,j]
                row.append(sum(3*int(counts[-p%3])-base for p in ph[h]))
            M.append(row)
    B,M,low,obj=map(np.array,(B,M,low,obj))
    den=factorial(s)*3**r
    # Lower-bound the unrestricted indexed N_21; only genuine nonnegative
    # dual counts can be subtracted. Cap rows are zero, so their signs are free.
    for allrows in (False,True):
        high=(~low) if allrows else np.zeros(len(low),bool)
        EQ=np.r_[E,M[low]/B[low,None]]
        res=linprog((obj@M)/den,A_ub=-M[high]/B[high,None] if high.any() else None,
                    b_ub=np.ones(high.sum()) if high.any() else None,
                    A_eq=EQ,b_eq=np.r_[T,-np.ones(low.sum())],bounds=(0,None),method="highs-ds")
        if not res.success:
            print((r,s),"LP",allrows,res.message,flush=True)
            continue
        w=np.zeros(len(B))
        w[low]=res.eqlin.marginals[len(T):]*den/B[low]
        if high.any(): w[high]=-res.ineqlin.marginals*den/B[high]
        best=None
        for Q in (1,10,100,1000,10**5,10**7):
            W=np.rint(Q*w).astype(np.int64)
            assert np.all(W[~low]>=0)
            z=Q*obj.astype(object)-W.astype(object)
            scores=z@M
            minima=[int(min(scores[G==h])) for h in range(len(T))]
            num=int(z@B)+sum(n*v for n,v in zip(T,minima))
            div=Q*den
            bound=-(-num//div)
            if best is None or bound>best[0]:
                best=(bound,num,div,np.count_nonzero(W),Q)
        print((r,s),"use all dual rows",allrows,"LP estimate",round(res.fun+int(obj@B)/den,4),
              "exact indexed lower bound, numerator, denominator, support, scale",best,flush=True)

for r in range(3,8):
    for s in ((1,3) if r<7 else (3,)):
        lower_bound(r,s)
```
