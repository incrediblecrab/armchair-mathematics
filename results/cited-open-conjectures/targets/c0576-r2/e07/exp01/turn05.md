```python
from itertools import combinations, product
from math import comb
from collections import Counter
import ctypes.util, importlib.util, shutil

print("exact solver availability:",
      {x:bool(importlib.util.find_spec(x)) for x in ("z3","pysat","swiglpk","pyscipopt")},
      {x:ctypes.util.find_library(x) for x in ("z3","gmp","qsopt_ex")},
      {x:shutil.which(x) for x in ("z3","cvc5","scip","soplex")},flush=True)
E=255
def sub(x,y):return x&y==x
def mask(i,j,k):return (1<<(i-1))|(1<<(j-1))|(1<<(k-1))
lines={mask(i,j,i^j) for i,j in combinations(range(1,8),2)}
def rk(x):return x.bit_count()+min(3,(E^x).bit_count())-int(E^x in lines)-3
cl=[x|sum(1<<i for i in range(8) if not x>>i&1 and rk(x|1<<i)==rk(x)) for x in range(256)]
F=[x for x in range(256) if cl[x]==x]
R=[r for r in F if rk(r)==3];H=[h for h in F if rk(h)==4]
def C(t,k):return comb(t,k) if t>=k else 0
# Fix a maximum rank-three height c on r, maximum hyperplane height h.
# For the star b_K=c+d_K, sum d<=g=a-c, 0<=d<=h-c.
# All off-star hyperplanes have b<=g by packing against r.
# If c+3>h, no other heavy can be coplanar with r, and two other
# heavies would either join a common H (impossible with r outside)
# or form the forbidden spanning triple. Thus at most one other heavy.
# Account for the point and line terms of this additional heavy conservatively.
closed=[]; left=[]
for a in range(3,9):
 for h in range(3,a-1):
  for c in range(3,h+1):
   g=a-c
   worst=10**9
   for r in R:
    ks=[K for K in H if sub(r,K)];k=len(ks)
    for ds in combinations(range(g+k),k):
     # Weak composition with sum <=g into k labelled increments.
     ds0=tuple(t-(ds[j-1]+1 if j else 0) for j,t in enumerate(ds))
     if max(ds0)>h-c:continue
     if max(c+d for d in ds0)<h and g<h:continue
     base=C(a-1,4)-sum(C(c+d,4) for d in ds0)+(1-g+sum(ds0))*C(c,3)+(k-1)*C(c,4)
     base-=(len(H)-k)*C(min(g,h),4)
     if c+3>h:
      loss=max([0]+[(a-t-1)*C(t,3) for t in range(3,min(g,c)+1)])
     else:
      loss=(max(sum(sub(s,K) for s in R) for K in H)-1)*max([0]+[(a-t-1)*C(t,3) for t in range(3,min(g,c)+1)])
     worst=min(worst,base-loss)
   (closed if worst>=0 else left).append((a,h,c,worst))
print("exact Q lower bounds closing (a,h,c) cells:",closed)
print("remaining cells:",[(a,h,c) for a,h,c,q in left])
```

