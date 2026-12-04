```python
import os
for v in ("OPENBLAS_NUM_THREADS", "OMP_NUM_THREADS", "MKL_NUM_THREADS"):
    os.environ[v] = "1"

from functools import lru_cache, reduce
from itertools import permutations, combinations_with_replacement
from math import comb, gcd
import numpy as np
from scipy.optimize import linprog

@lru_cache(None)
def K(c,i,j):
    if min(i,j)<0 or i+j>sum(c): return 0,0
    if sum(c)==0: return 1,0
    h=next(t for t,x in enumerate(c) if x)
    d=tuple(x-(t==h) for t,x in enumerate(c))
    def rot(z,k):
        a,b=z
        return ((a,b),(-b,a-b),(b-a,-a))[k%3]
    return tuple(map(sum,zip(K(d,i,j),rot(K(d,i-1,j),h),rot(K(d,i,j-1),2*h))))

def instance(r,s):
    m=(21+2*r-s)//2
    U=[(0,)] if s==1 else [(0,0,0),(0,0,1),(0,1,2)]
    T=[(3**r-1)//2] if s==1 else [(3**(r-2)-1)//2,3**(r-1),3**(r-2)]
    C=[(m-i-j,i,j) for i in range(m+1) for j in range(m-i+1)]
    H=[(h,c) for h,u in enumerate(U) for c in C
       if (h!=0 or c[1]<=c[2]) and (h!=2 or c[0]>=c[1]>=c[2])
       and max(2*c[t]+u.count(t) for t in range(3))<=2*m+s-3]
    rows=[]; base=[]; M=[]; forced=[]
    for b in combinations_with_replacement(range(3),s):
        neg=tuple(sorted(-t%3 for t in b))
        ph=[[sum(x*y for x,y in zip(b,p))%3 for p in permutations(u)] for u in U]
        for _,i,j in C:
            if (sum(b)+i+2*j)%3 or (b,i,j)>(neg,j,i): continue
            wt=sum(t!=0 for t in b)+i+j
            if not wt: continue
            f=(wt<=3 or (2 not in b and sum(b)+i+2*j==21)
               or (2 not in neg and sum(neg)+j+2*i==21))
            row=[]
            for h,c in H:
                A,B=K(c,i,j)
                tr=(2*A-B,-A-B,2*B-A)
                row.append(sum(tr[k] for k in ph[h]))
            rows.append((b,i,j));M.append(row);forced.append(f)
            base.append(len(ph[0])*comb(m,i)*comb(m-i,j))
    return H,T,rows,np.array(M),np.array(base),np.array(forced)

def certify(r,s):
    H,T,rows,M,B,F=instance(r,s)
    G=np.array([h for h,c in H])
    E=(G==np.arange(len(T))[:,None]).astype(int)
    # First try using only exact zero rows, then additionally rows with
    # nonnegative dual counts. Find sparse integer separation certificates.
    for full in (False,True):
        ix=np.r_[np.flatnonzero(F),np.arange(len(F)) if full else np.flatnonzero(F)]
        sg=np.r_[np.ones(F.sum(),int),-np.ones(len(ix)-F.sum(),int)]
        # Variables y>=0 and free group lower bounds l. Seek min l1
        # subject to scores per column >= l[h] and total gap >= 1.
        V=M[ix]*(sg/B[ix])[:,None]
        A=np.vstack((np.c_[-V.T,E.T],np.r_[-sg,-np.array(T)][None,:]))
        sol=linprog(np.r_[np.ones(len(ix)),np.zeros(len(T))],A_ub=A,
                    b_ub=np.r_[np.zeros(len(H)),-1],bounds=[(0,None)]*len(ix)+[(None,None)]*len(T),
                    method="highs-ds")
        if not sol.success: continue
        def exact(w):
            z=w.astype(object)
            scores=z@M
            mins=[int(min(scores[G==h])) for h in range(len(T))]
            return int(z@B)+sum(n*v for n,v in zip(T,mins))
        best=None
        raw=sol.x[:len(ix)]/B[ix]
        for e in range(12):
            for f in (1,2,3,5,7):
                w=np.zeros(len(rows),np.int64)
                np.add.at(w,ix,sg*np.rint(raw*(f*10**e)).astype(np.int64))
                d=reduce(gcd,map(int,w),0)
                if not d: continue
                w//=d
                assert np.all(w[~F]<=0)
                if exact(w)>0:
                    key=(np.count_nonzero(w),max(abs(w)),sum(abs(w)))
                    if best is None or key<best[0]: best=key,w.copy()
            if best is not None: break
        if best is None: continue
        w=best[1]
        # Greedily drop coefficients, then shrink toward zero using concavity
        # of the separation gap on every coordinate segment.
        for sweep in range(4):
            changed=False
            for j in sorted(np.flatnonzero(w),key=lambda j:abs(w[j])*int(B[j])):
                v=int(w[j]); sign=1 if v>0 else -1
                lo,hi=0,abs(v)
                while lo<hi:
                    mid=(lo+hi)//2; w[j]=sign*mid
                    if exact(w)>0: hi=mid
                    else: lo=mid+1
                w[j]=sign*lo; changed|=(w[j]!=v)
            if not changed: break
        # The row indexing is lexicographic in (sorted b,i,j), omitting the
        # zero row and applying the length and sign checks in instance().
        print((r,s),"forced-only",not full,"rows",len(rows),"gap",exact(w),
              "sparse row-index:weight",[(int(j),int(w[j])) for j in np.flatnonzero(w)],flush=True)
        return
    print((r,s),"no certificate",flush=True)

for r in range(3,8):
    for s in ((1,3) if r<7 else (3,)):
        certify(r,s)
```
