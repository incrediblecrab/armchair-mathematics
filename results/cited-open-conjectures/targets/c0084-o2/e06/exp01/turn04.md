```python
import numpy as np
from collections import Counter

def mv(M,p):
    a,b,c,d=M; x,y=p
    return a*x+b*y,c*x+d*y
def mm(M,N):
    a,b,c,d=M; e,f,g,h=N
    return a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h
Id=(1,0,0,1)
s1=(-1,0,3,1); s2=(1,1,0,-1); st=(1,0,-3,-1)
F=[Id]
for m in F:
    for s in (s1,s2):
        n=mm(m,s)
        if n not in F: F.append(n)
mr=[[F.index(mm(m,s)) for m in F] for s in (st,s1,s2)]
D=[mv(m,(0,1)) for m in F]
H=np.array([(1,0),(0,1),(1,1),(2,1),(3,1),(3,2),(-1,0),(0,-1),(-1,-1),(-2,-1),(-3,-1),(-3,-2)],dtype=np.int16)
# Finite-part fiber is empty iff all of its support values are -inf.
inf=-10000
shift=np.array([[D[f] if i==0 else (0,0) for f in mr[i]] for i in range(3)],dtype=np.int16)@H.T
A=np.full((12,12),inf,dtype=np.int16)
A[0,:]=0
lookup={(0,0,0):A}
layer=[(0,0,0)]
K=5
for L in range(16*K+6):
    nxt=[]
    for a,b,f in layer:
        P=lookup[a,b,f]
        for i in range(3):
            c,d=D[f] if i==0 else (0,0)
            w=(a+c,b+d,mr[i][f])
            if w in lookup: continue
            R=P[mr[i]]
            lookup[w]=np.maximum(P,np.where(R==inf,inf,R+shift[i]))
            nxt.append(w)
    layer=nxt
strides=[np.max(np.array([mv(m,p) for m in F])@H.T,axis=0) for p in ((1,0),(0,1))]
print("support strides:",[s.tolist() for s in strides])
def supp(g,n,m,f):
    a,b=mv(F[g],(n,m))
    return lookup[a,b,f]
def grow(P,n,m):
    return np.where(P==inf,inf,P+n*strides[0]+m*strides[1])
for cap in (0,1,2,3,4):
    defects=Counter(); ex=None
    for g in range(12):
        for f in range(12):
            for n in range(K+1):
                for m in range(K+1):
                    n0=min(n,cap); m0=min(m,cap)
                    pred=grow(supp(g,n0,m0,f),n-n0,m-m0)
                    Q=supp(g,n,m,f)
                    k=np.count_nonzero(Q!=pred)
                    if k:
                        defects[n>cap,m>cap]+=1
                        if ex is None: ex=(g,f,n,m,k)
    print("cap",cap,"bad top templates",dict(defects),"first",ex)
for n,m in [(0,0),(1,0),(0,1),(1,1),(2,0),(0,2),(2,2),(5,5)]:
    big=Counter(); empty=0
    for g in range(12):
        for f in range(12):
            P=supp(g,n,m,f)
            empty+=np.sum(P[:,0]==inf)
            C=(P-n*strides[0]-m*strides[1])[P!=inf]
            big.update(C.tolist())
    print("base",n,m,"empty fibers",int(empty),"support offsets",sorted(big.items()))
```
