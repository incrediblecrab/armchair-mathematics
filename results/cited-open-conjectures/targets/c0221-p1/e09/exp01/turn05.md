```python
from functools import lru_cache
from collections import defaultdict
import numpy as np
import sympy as sp

p = 1009

@lru_cache(None)
def comp(n,d):
    if d < 0: return ()
    if n == 1: return ((d,),)
    return tuple((i,)+u for i in range(d+1) for u in comp(n-1,d-i))

def stack(r,B):
    n=len(r)
    cols=[(t,b) for t in comp(n,3) for b in comp(n,B)
          if all(tj<=h+2*bj for tj,h,bj in zip(t,r,b))]
    rows=defaultdict(list)
    for i,(t,b) in enumerate(cols):
        for j in range(n):
            for k in range(1,b[j]+1):
                h=r[j]+2*(b[j]-k)
                for s in range(min(2*k,t[j])+1):
                    if h<t[j]-s: continue
                    tt=t[:j]+(t[j]-s,)+t[j+1:]
                    bb=b[:j]+(b[j]-k,)+b[j+1:]
                    rows[k,s,tt,bb].append((i,h))
    A=np.zeros((len(rows),len(cols)),dtype=np.int64)
    L=np.zeros_like(A)
    for i,key in enumerate(sorted(rows)):
        for j,h in rows[key]:
            A[i,j]+=1
            L[i,j]+=h
    return A,L

def pivot(M,limit=None):
    M=M.copy()%p
    h,w=M.shape
    idx=list(range(h)); R=[]; C=[]; prod=1
    for j in range(w):
        i=len(R)
        v=np.flatnonzero(M[i:,j])
        if not len(v): continue
        z=i+int(v[0])
        idx[z],idx[i]=idx[i],idx[z]
        if z!=i: M[[i,z]]=M[[z,i]]
        a=int(M[i,j]); prod=prod*a%p
        R.append(idx[i]); C.append(j)
        M[i+1:,j:]=(M[i+1:,j:]-(M[i+1:,j]*pow(a,-1,p)%p)[:,None]*M[i,j:])%p
        if len(R)==limit: break
    return R,C,prod

def lift(r,B):
    a,l=stack(r,B)
    R,C,det=pivot(a)
    F=sorted(set(range(a.shape[1]))-set(C))
    sampled=len(pivot(a+l)[0])
    A=sp.Matrix(a); L=sp.Matrix(l)
    W=A.extract(R,C); V=W.inv(method="DM")
    order=C+F
    H=(-V*A.extract(R,F)).col_join(sp.eye(len(F))).extract(
        [order.index(i) for i in range(A.cols)],range(len(F)))
    assert (A*H).is_zero_matrix
    if sampled>len(C):
        rows,cols,d=pivot(a+l,len(C)+1)
        print("JUMP",r,B,"classical",len(C),det,"q=1 minor mod 1009",d,rows,cols,flush=True)
        return
    AC=A.extract(range(A.rows),C)
    LC=L.extract(range(A.rows),C)
    LH=L*H
    U=-V*LH.extract(R,range(H.cols)); T=-V*L.extract(R,C)
    assert (LH+AC*U).is_zero_matrix,("first obstruction",r,B)
    defect=AC*T+LC
    span=sp.zeros(len(C),0)
    new=U
    increments=[]
    while new.cols:
        piv=span.row_join(new).rref()[1]
        ids=[j-span.cols for j in piv if j>=span.cols]
        if not ids: break
        new=new.extract(range(new.rows),ids)
        assert (defect*new).is_zero_matrix,("higher obstruction",r,B,increments)
        increments.append(len(ids))
        span=span.row_join(new)
        new=T*new
    print("r,B",r,B,"shape",a.shape,"classical and q=1 ranks",len(C),sampled,
          "pivot det mod 1009",det,"exact lifted nullity",len(F),
          "Krylov increments",increments,flush=True)

for n,z in [(5,3),(5,1),(5,2),(5,4),(4,1),(4,2),(4,3)]:
    lift((0,)*z+(1,)*(n-z),2)
```
