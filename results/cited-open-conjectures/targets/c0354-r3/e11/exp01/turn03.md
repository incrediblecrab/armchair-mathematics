```python
from math import comb
from functools import cache
from collections import Counter
import numpy as np
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0
@cache
def K(t,i):
    return sum(comb(t+2*i,j) for j in range(i+1))
def I(n,t):
    if t==0: return 1<<n
    i,o=divmod(n-t,2)
    return K(t,i)<<o
@cache
def P(h,p,q):
    if min(p,q)==0: return I(h+p+q,max(p,q))
    return max(K(p,i)*K(q,h//2-i) for i in range(h//2+1))<<(h%2)
@cache
def T(h):
    return tuple((a,j-a) for j in range(h//2) for a in range(j+1))
@cache
def N(h,j):
    return sum(C(h,min(k-2*j,h-k)) for k in range(h+1))
@cache
def B(h,a,b):
    if not a+b: return 1<<h
    return min(N(h,a+b),U(h-2*(a+b),2*a,2*b))
@cache
def U(h,p,q):
    if p>q: return U(h,q,p)
    v=P(h,p,q)
    if p<=1 or not h: return v
    w=sum(C(p,a)*C(q,b)*B(h,a,b) for a,b in T(h))
    n=h+p+q
    if n<=150: w=min(w,I(n,p)*I(n,q)//(1<<n))
    return max(v,w)

ts=T(12)
@cache
def row(d,e,r,s):
    return tuple(C(d,a-r)*C(e,b-s) for a,b in ts)
def keys(p,q,level):
    def ds(m):
        return [m] if level==0 else sorted({0,min(m,2),m//2,m})
    return ((d,e,r,s) for r,s in [(1,0),(0,1),(2,0),(1,1),(0,2)]
            if r<=p and s<=q for d in ds(p-r) for e in ds(q-s))
def lp(p,q,level,bnd):
    w=row(p,q,0,0)
    cap=[(min(N(12,a+b),bnd(12-2*(a+b),2*a,2*b)) if a+b else 4096)
         if wi else 0 for (a,b),wi in zip(ts,w)]
    prod=P(12,p,q)
    t=sum(z*wi for z,wi in zip(cap,w))
    if t<=prod: return t,[]
    rows=[]; rhs=[]; ids=[]
    for d,e,r,s in keys(p,q,level):
        c=row(d,e,r,s); z=bnd(12-2*(r+s),d+2*r,e+2*s)
        if sum(x*y for x,y in zip(c,cap))>z:
            rows.append(c); rhs.append(z); ids.append((d,e,r,s))
    if not rows: return t,[]
    mat=np.array(rows,dtype=float)*cap/np.array(rhs,dtype=float)[:,None]
    res=linprog(-np.array(w,dtype=float)*cap/prod,A_ub=mat,b_ub=np.ones(len(rhs)),
                bounds=(0,1),method="highs-ds")
    assert res.success,res.message
    D=1<<40
    y=[max(0,round(float(f)*D*prod/z)) for f,z in zip(-res.ineqlin.marginals,rhs)]
    nz=[(m,c,z,key) for m,c,z,key in zip(y,rows,rhs,ids) if m]
    num=sum(m*z for m,c,z,key in nz)
    for i,(bi,wi) in enumerate(zip(cap,w)):
        num+=bi*max(0,D*wi-sum(m*c[i] for m,c,z,key in nz))
    return min(t,num//D),[key for m,c,z,key in nz]

# Exclude huge q cheaply by the monotone upper bound W(2q) and
# the single feasible product K(q,6). Check every q below 3000.
W=[sum(N(12,j)*C(t,j) for j in range(6)) for t in range(5999)]
raw=[]; left=[]
for q in range(1,3000):
    if W[2*q]<=K(q,6): continue
    for p in range(1,q+1):
        v=P(12,p,q)
        if W[p+q]<=v: continue
        raw.append((p,q))
        if p>1 and sum(w*B(12,a,b) for w,(a,b) in zip(row(p,q,0,0),ts))>v:
            left.append((p,q))
print("Raw survivors / certified box survivors / largest q:",len(raw),len(left),max(q for p,q in left),flush=True)
for label,bnd in [("proved recursive bounds",U),("diagnostic lower products only",P)]:
    rem=left[:]
    for lev in [0,1]:
        out=[]
        for p,q in rem:
            v,_=lp(p,q,lev,bnd)
            if v>P(12,p,q): out.append((p,q))
        print(label,"section level",lev,"input",len(rem),"unresolved",len(out),
              "largest q",max((q for p,q in out),default=0),flush=True)
        rem=out
    print("unresolved by q band",sorted(Counter((q//10)*10 for p,q in rem).items()),flush=True)
    for p,q in [(2,2),(2,3),(3,3),(5,5),(10,10),(20,30)]:
        v,k=lp(p,q,1,bnd)
        print(label,(p,q),"P / upper / active keys",P(12,p,q),v,k,flush=True)
```
