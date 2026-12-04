```python
import os
for v in ("OPENBLAS_NUM_THREADS","OMP_NUM_THREADS","MKL_NUM_THREADS"):
    os.environ[v]="1"
import numpy as np
from itertools import product
from functools import lru_cache
from math import comb
from scipy.optimize import linprog

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

def splits(x):
    return [(u,v,x-u-v) for u in range(x+1) for v in range(x-u+1)]

@lru_cache(None)
def factor(s,p,q,a,b):
    # Fix a random a-set positive and a disjoint b-set negative inside a group.
    # Return low coefficients in E[1_consistent * X^(remaining positives)
    #                                       * (1+X)^(number of deleted literals)].
    h=[0,0,0]
    den=C(s,a)*C(s-a,b)
    for i in range(min(p,a)+1):
        for j in range(min(q,b)+1):
            w=C(p,i)*C(s-p-q,a-i)*C(q,j)*C(s-p-q-a+i,b-j)
            for k in range(3):
                h[k]+=w*C(i+j,k-p+i)
    return np.array(h)/den

def mul(A,B):
    a,b,c=A; x,y,z=B
    return np.array([a*x,b*x+a*y,c*x+b*y+a*z])

@lru_cache(None)
def flags(n,r,cts):
    sizes=(r,7-r,n-7)
    T=[]
    for c in cts:
        for p in splits(c):
            for q in splits(7-c):
                if any(i+j>s for i,j,s in zip(p,q,sizes)):continue
                if not (p[1] or q[0] or (p==(r,0,0) and q==(0,7-r,0))):continue
                T.append((c,p,q))
    I=len(T)
    fc=[]
    for j,s in enumerate(sizes):
        opts={}
        for h in range(1+min(s,7 if j<2 else 3)):
            for a in range(h+1):
                b=h-a
                opts[a,b]=np.array([factor(s,p[j],q[j],a,b) for c,p,q in T]).T
        fc.append(opts)
    ops=list(product(*fc))
    F=np.array([mul(mul(fc[0][u],fc[1][v]),fc[2][w]) for u,v,w in ops])
    inv=[ops.index(tuple((b,a) for a,b in op)) for op in ops]
    H=np.array([sum(a+b for a,b in op) for op in ops])
    simple=3*F[:,0]+2*F[:,1]+F[:,2]
    # For antipodal identifications, polynomial becomes (L_minus+X*L_plus)/(1+X).
    # If G=L_minus+X*L_plus then score of G/(1+X) is 2*G0+G1+G2.
    folded=2*F[:,0]+F[:,1]+F[:,2]+F[inv,0]+F[inv,1]
    reduction=np.vstack([simple[H>=1],folded[H>=2]])
    layers=[]
    for k in product(*(range(s+1) for s in sizes)):
        layers.append([np.prod([C(s-i-j,h-i)/C(s,h) for s,i,j,h in zip(sizes,p,q,k)])
                       for c,p,q in T])
    return T,reduction,np.array(layers)

def run(n,counts):
    cts=tuple(i for i,v in enumerate(counts) if v)
    key=[]; blocks=[]; vals=[]; ranges={}
    for r in cts:
        T,R,L=flags(n,r,cts)
        l=len(key);key.extend((r,c,p,q) for c,p,q in T);u=len(key)
        ranges[r]=slice(l,u)
        blocks.append(np.vstack([R/52,L]))
    N=len(key); E=[]; v=[]
    for k,(r,c,p,q) in enumerate(key):
        rev=(c,r,(p[0],q[0],r-p[0]-q[0]),(p[1],q[1],7-r-p[1]-q[1]))
        j=key.index(rev)
        if k<j:
            row=np.zeros(N);row[k]=counts[r];row[j]=-counts[c];E.append(row);v.append(0)
        if p==(r,0,0) and q==(0,7-r,0):
            row=np.zeros(N);row[k]=1;E.append(row);v.append(1)
    for r,c in product(cts,repeat=2):
        E.append([int((r,c)==t[:2]) for t in key]);v.append(counts[c])
    A=[]; used=set()
    for it in range(120):
        res=linprog(np.zeros(N),A_eq=E,b_eq=v,A_ub=np.array(A) if A else None,
                    b_ub=np.ones(len(A)) if A else None,bounds=(0,None),method="highs")
        if not res.success:return res.status,it
        adds=0
        for ri,r in enumerate(cts):
            B=blocks[ri];h=B@res.x[ranges[r]]
            for j in np.argsort(h)[-20:][::-1]:
                if h[j]<=1+1e-8:break
                if (r,j) not in used:
                    used.add((r,j))
                    row=np.zeros(N);row[ranges[r]]=B[j];A.append(row);adds+=1
        if not adds:return 0,it
    return -1,it

for z,v,e,ns in [(0,0,53,range(20,30)),(0,1,51,range(20,27)),
                   (0,2,49,range(20,27)),(0,3,47,range(21,27)),(0,4,45,range(22,27)),
                   (0,5,43,range(23,27)),(1,0,50,range(21,28)),(1,1,48,range(22,27))]:
    for n in ns:
        print((n,z,v,e),run(n,(z,v,e)),flush=True)
    flags.cache_clear()
```
