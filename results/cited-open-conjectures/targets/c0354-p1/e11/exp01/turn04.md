```python
from math import comb
from functools import cache
from fractions import Fraction
from hashlib import sha256
from time import monotonic

start = monotonic()
D = 15
@cache
def C(n,k):
    return comb(n,k) if 0 <= k <= n else 0
@cache
def L(n,k):
    return sum(C(n,i) for i in range(k+1))
@cache
def K(n,t):
    if t==0:
        return 1<<n
    r=(n-t)//2
    return (1<<(n-t-2*r))*L(t+2*r,r)

# Independent bounds for the number of traces from a single layer:
# (i) diameter <=15-2a-2b, using the binary Hamming theorem;
# (ii) Harris for the up/down closures, then Katona;
# (iii) rank-by-rank complete intersection theorem.
def rank_bound(k,h):
    if h>k: return 0
    if h<=0: return C(D,k)
    return max(sum(C(h+2*r,i)*C(D-h-2*r,k-i)
                   for i in range(h+r,min(k,h+2*r)+1))
               for r in range((D-h)//2+1))

layers=[(a,b) for a in range(7) for b in range(7-a)]
H={}
for a,b in layers:
    dia=K(D,2*(a+b))
    harris=K(D,2*a)*K(D,2*b)//(1<<D)
    uniform=sum(rank_bound(k,max(2*a,2*k-D+2*b)) for k in range(D+1))
    H[a,b]=min(dia,harris,uniform)
print("independent layer caps (a,b,H)",[(a,b,H[a,b]) for a,b in layers],flush=True)

# T(r,0) forces at most r omissions in U=p+2r and at most
# k=8-r inclusions in V=q+2(7-r)+1. Below rank k on the right
# count everything. On rank k, fixing rank i on the left gives an
# independent set in KG(U,i) x KG(V,k): disjointness in both
# factors would violate q-union. The Hoffman bound on the product
# gives density <= max(i/U,k/V), also for i=0 by ordinary EKR.
# T(r,1) follows by reverse-complement with p,q exchanged.
@cache
def left_data(p,r):
    U=p+2*r
    return L(U,r),tuple((C(U,i),C(U-1,i-1)) for i in range(r+1))
@cache
def right_data(q,r):
    k=8-r
    V=q+2*(7-r)+1
    return L(V,k-1),C(V,k),C(V-1,k-1)
def single(p,q,r):
    mass,levels=left_data(p,r)
    base,shell,star=right_data(q,r)
    return mass*base+sum(max(leftstar*shell,total*star) for total,leftstar in levels)

P={x:[L(x+2*r,r) for r in range(8)] for x in range(2,729)}
ws={x:[C(x,a) for a in range(8)] for x in P}
# Factor all b-sums first, so that the zero-top bound is cheap to replay.
right={q:[sum(H[a,b]*ws[q][b] for b in range(7-a)) for a in range(7)] for q in P}
failed_zero=[]
failed_top=[]
num_top=0
worst=None
for q in range(2,729):
    for p in range(2,q+1):
        split=[2*x*y for x,y in zip(P[p],reversed(P[q]))]
        B=max(split)
        u=sum(x*y for x,y in zip(ws[p],right[q]))
        if u>B: failed_zero.append((p,q))
        for r in range(max(0,7-q),min(7,p)+1):
            for e,h in ((0,single(p,q,r)),(1,single(q,p,7-r))):
                num_top+=1
                if h>B:
                    failed_top.append((p,q,r,e,h-B))
                    if worst is None or h*worst[1]>worst[0]*B:
                        worst=(h,B,p,q,r,e)
        if (p,q) in ((2,2),(3,4)):
            print("priority",p,q,"zero layer UB",u,"single-top UBs",
                  [(r,single(p,q,r),single(q,p,7-r)) for r in
                   range(max(0,7-q),min(7,p)+1)],"splits",split,flush=True)
def digest(xs):
    return sha256("".join(",".join(map(str,x))+"\n" for x in xs).encode()).hexdigest()
print("single-top tested",num_top,"unresolved",len(failed_top),"worst",worst,
      "examples",failed_top[:32],"sha256",digest(failed_top),flush=True)
for lab,arr in (("zero",failed_zero),("one",sorted({(p,q) for p,q,*_ in failed_top}))):
    ar={}
    for p,q in arr: ar.setdefault(p,[]).append(q)
    print(lab,"unresolved pairs",len(arr),"p range",(min(ar),max(ar)) if ar else None,
          "q max",max((q for p,q in arr),default=None),"sha256",digest(arr),
          "rows p:(min,max,count)",[(p,min(ar[p]),max(ar[p]),len(ar[p])) for p in ar
                                    if p<=15 or p%20==0 or p==max(ar)],flush=True)
coeff=(696,19048,320232,3386688,21283680,74603520,165150720)
for x in (722,723):
    print("earlier-caps conditional R",x,sum(Fraction(c,x**j) for j,c in enumerate(coeff,1)))
print("elapsed",round(monotonic()-start,1),flush=True)
```
