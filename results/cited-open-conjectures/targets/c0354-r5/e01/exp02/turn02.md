```python
from math import comb
from itertools import batched
import numpy as np

N = 50
# L[m,s] is the number of subsets of [m] of size at most s-1.
L = np.zeros((N+1, N+2), dtype=np.int64)
K = np.zeros((N+1, N+1), dtype=np.int64)
for m in range(N+1):
    for s in range(1, N+2):
        L[m,s] = L[m,s-1] + (comb(m,s-1) if s-1 <= m else 0)
    for t in range(1,m+1):
        e = (m-t) % 2
        K[m,t] = int(L[m-e,1+(m-e-t)//2]) << e

B = np.zeros((N+1,N+1,N+1), dtype=np.int64)
for n in range(N+1):
    for m in range(n+1):
        np.maximum(B[n], K[m,:,None]*K[n-m,None,:], out=B[n])

def cases(c):
    for n in range(max(4,c),N+1):
        for a in range(n-c+1):
            b = n-c-a
            for p in range(2,min(n//2,a+c)+1):
                for q in range(p,min(n-p,b+c)+1):
                    if (p == q and a > b) or (a < p and b < q):
                        continue
                    if (p,q,a,c,b) != (2,2,12,3,12):
                        yield (n,p,q,a,b)

def optimize(batch,c,trace=False):
    n,p,q,a,b = np.array(batch,dtype=np.intp).T
    A, H = a-p, b-q
    D = None
    history = []
    for i in range(c//2,-1,-1):
        j = c-i
        u = np.arange(j-i+1)[None,:]
        def volume(m,twice):
            return L[m[:,None], np.clip(1+twice//2,0,N+1)]
        al = volume(a,A[:,None]-u)
        bh = volume(b,H[:,None]+u)
        score = al[:,:,None]*bh[:,None,:]
        if i != j:
            ah = volume(a,A[:,None]+u)
            bl = volume(b,H[:,None]-u)
            score += ah[:,:,None]*bl[:,None,:]
        score *= comb(c,i)
        if D is not None:
            rows,k,_ = D.shape
            V = np.zeros((rows,k+2,k),dtype=np.int64)
            for s in range(3):
                np.maximum(V[:,s:s+k,:],D,out=V[:,s:s+k,:])
            W = np.zeros_like(score)
            for s in range(3):
                np.maximum(W[:,:,s:s+k],V,out=W[:,:,s:s+k])
            score += W
        D = score
        if trace:
            history.append(D[0].copy())
    return history if trace else D.max(axis=(1,2))

def certificate(row,c):
    n,p,q,a,b = row
    hist = optimize([row],c,True)
    u,v = map(int,np.unravel_index(hist[-1].argmax(),hist[-1].shape))
    R,T = [0]*(c+1),[0]*(c+1)
    for i in range(c//2+1):
        j = c-i
        R[i],R[j] = a-p-u,a-p+u
        T[i],T[j] = b-q-v,b-q+v
        if i < c//2:
            P = hist[-2-i]
            _,u,v = max((P[x,y],x,y)
                        for x in range(max(0,u-2),min(u+1,len(P)))
                        for y in range(max(0,v-2),min(v+1,len(P))))
    x = [min(a,r//2) for r in R]
    y = [min(b,s//2) for s in reversed(T)]
    active = [i for i in range(c+1) if min(x[i],y[i])>=0]
    size = sum(comb(c,i)*sum(comb(a,k) for k in range(x[i]+1))*
               sum(comb(b,k) for k in range(y[i]+1)) for i in active)
    mi = min(max(0,a-x[i]-x[j])+max(0,i+j-c) for i in active for j in active)
    mo = min(max(0,b-y[i]-y[j])+max(0,c-i-j) for i in active for j in active)
    splits = [(m,int(K[m,p])*int(K[n-m,q])) for m in range(p,n-q+1)]
    prod = max(z for _,z in splits)
    assert size == int(hist[-1].max()) and mi>=p and mo>=q and size>prod
    return dict(n=n,p=p,q=q,a=a,c=c,b=b,twice_R=R,twice_T=T,size=size,
                min_intersection=mi,min_common_omission=mo,product=prod,
                best_splits=[m for m,z in splits if z==prod])

def scan():
    totals = [0]*5
    nearest = None
    nearest_interior = None
    first_interior = None
    for c in range(1,13):
        counts = [0]*5
        for batch in batched(cases(c),512):
            n,p,q,a,b = np.array(batch,dtype=np.intp).T
            opt = optimize(batch,c)
            prod = B[n,p,q]
            ends = np.maximum(K[a,p]*K[b+c,q],K[a+c,p]*K[b,q])
            if np.any(opt>prod):
                ix = int(np.flatnonzero(opt>prod)[0])
                print("WIN",certificate(batch[ix],c),flush=True)
                return
            interior = opt>ends
            for k,val in enumerate((len(batch),np.sum(opt==prod),np.sum(opt==0),
                                    np.sum(interior),np.sum(interior & (opt==prod)))):
                counts[k] += int(val)
            for k in np.flatnonzero((opt>0)&(opt<prod)):
                s,z = int(opt[k]),int(prod[k])
                if nearest is None or s*nearest[1]>nearest[0]*z:
                    nearest = (s,z,batch[k],c,int(ends[k]))
                if interior[k] and (nearest_interior is None or
                                    s*nearest_interior[1]>nearest_interior[0]*z):
                    nearest_interior = (s,z,batch[k],c,int(ends[k]))
            for k in np.flatnonzero(interior):
                item = (batch[k],c,int(opt[k]),int(prod[k]),int(ends[k]))
                if first_interior is None or item < first_interior:
                    first_interior = item
        totals = [u+v for u,v in zip(totals,counts)]
        print("c",c,"tested/tie/empty/beat_both_endpoint_products/beat_endpoints_and_tie_B",
              counts,flush=True)
    print("totals",totals)
    print("closest strict loss (DP,B,(n,p,q,a,b),c,endpoint)",nearest)
    print("closest strict loss beating both endpoints",nearest_interior)
    print("first case beating both endpoints",first_interior)

scan()
```
