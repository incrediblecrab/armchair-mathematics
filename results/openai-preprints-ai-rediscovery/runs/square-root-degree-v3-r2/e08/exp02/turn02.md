```python
from fractions import Fraction as F
from itertools import product
from math import comb,prod
import numpy as np
from scipy.optimize import linprog

# Exact exhaustive three-input frontier, including breakpoints above the winning range.
b=3
pts=[s for s in product((-1,0,1), repeat=b) if next((x for x in s if x),0)==1]
exps=list(product(range(3),repeat=b))
w=np.array([2**s.count(0) for s in pts],dtype=np.int16)
z=np.array([sum(s) for s in pts],dtype=np.int16)
M=np.array([[prod(((0,1,0),(-1,0,1),(1,-2,1))[e][x+1]
                  for e,x in zip(a,s)) for a in exps] for s in pts],dtype=np.int16)
rs=[F(1),F(3,2),F(2)]
def cost(a,r):
    i,j=a.count(1),a.count(2)
    return (i+r*j)/(1 if i%2 else r)
grids={r:sorted({cost(a,r) for a in exps}) for r in rs}
ranks={r:np.array([grids[r].index(cost(a,r)) for a in exps]) for r in rs}
best={r:np.full(len(grids[r]),-999) for r in rs}
odd=np.array([a.count(1)%2 for a in exps],dtype=bool)
cnt=0
for start in range(0,3**len(pts),32768):
    f=((np.arange(start,min(start+32768,3**len(pts)))[:,None]//
        (3**np.arange(len(pts))))%3-1).astype(np.int16)
    f=f[(f*f)@w==16]
    if not len(f): continue
    cnt+=len(f)
    nz=np.where(odd,(f@M)!=0,((f*f)@M)!=0)
    val=f@(w*z)
    for r in rs:
        np.maximum.at(best[r],np.max(nz*ranks[r],axis=1),val)
print("stationary odd ternary tables for b=3:",cnt)
for r in rs:
    print("r",r,[(str(d),str(F(int(v),16))) for d,v in
                 zip(grids[r],np.maximum.accumulate(best[r])) if v!=-999])

# A rational dual checker for an interval of ratios [lo,hi].
# Relax the T constraint at lo, and the T^2 constraint at hi.
b=5
def orb(p,m,i,j):
    if i+j>p+m: return 0
    return comb(p+m-i,j)*sum((-1)**k*comb(m,k)*comb(p,i-k)
                    for k in range(max(0,i-p),min(i,m)+1))
def model(A,B):
    H=[]; h=[]; mean=[0]*(len(A)+len(B)); c=mean.copy()
    for p in range(b+1):
        for m in range(min(p,b-p)+1):
            t=[orb(p,m,i,j) for i,j in A]+[0]*len(B)
            v=[0]*len(A)+[orb(p,m,i,j) for i,j in B]
            wt=comb(b,p)*comb(b-p,m)*2**(b-p-m)*(1+(p!=m))
            for k in range(len(t)):
                mean[k]+=wt*v[k]
                c[k]+=2*(p-m)*wt*t[k]
            H.extend([[x-y for x,y in zip(t,v)],[-x-y for x,y in zip(t,v)],v])
            h.extend([0,0,1])
    return H,h,mean,c
from functools import lru_cache
@lru_cache(None)
def cert(A,B):
    H,h,m,c=model(A,B)
    lp=linprog(-np.array(c),A_ub=H,b_ub=h,A_eq=[m],b_eq=[4**b//2],
               bounds=(None,None),method='highs')
    assert lp.success
    Q=lambda a:F(float(a)).limit_denominator(10**7)
    y=list(map(Q,-lp.ineqlin.marginals)); u=Q(-lp.eqlin.marginals[0])
    assert min(y)>=0 and all(sum(v*row[k] for v,row in zip(y,H))+u*m[k]==ck
                              for k,ck in enumerate(c))
    return (sum(v*d for v,d in zip(y,h))+u*(4**b//2))/4**b
ij=[(i,j) for i in range(b+1) for j in range(b+1-i)]
def investigate(lo,hi):
    a={(i,j):i+lo*j for i,j in ij if i%2}
    v={(i,j):j+(F(i)/hi if hi is not None else 0) for i,j in ij if not i%2 and i+j}
    grid=sorted(set(a.values())|set(v.values())|{F(1)})
    rows=[]
    for d in grid:
        if not (1<=d<F(125,64)**2): continue
        ub=cert(tuple(k for k in a if a[k]<=d),tuple(k for k in v if v[k]<=d))
        rows.append((d,ub))
    return rows
for lo,hi in [(F(0),F(1,2)),(F(1,2),F(1)),(F(1),F(3,2)),(F(3,2),F(2)),(F(2),None)]:
    rows=investigate(lo,hi)
    print("b=5 interval",lo,hi, "strict-win not excluded at",
          [(str(d),str(u)) for d,u in rows if u*u>d],
          "of",len(rows),"breakpoints")
```
