```python
from itertools import accumulate, batched
from math import comb
from fractions import Fraction
import numpy as np

N = 50
L = np.zeros((N+1, N+2), dtype=np.int64)
K = np.zeros((N+1, N+1), dtype=np.int64)
for m in range(N+1):
    row = list(accumulate(comb(m,k) for k in range(m+1)))
    L[m,1:m+2] = row
    L[m,m+2:] = 1 << m
    for t in range(2,m+1):
        e = (m-t) % 2
        K[m,t] = int(L[m-e,1+(m-e-t)//2]) << e
B = np.zeros((N+1,N+1,N+1),dtype=np.int64)
for n in range(N+1):
    for m in range(n+1):
        np.maximum(B[n], K[m,:,None]*K[n-m,None,:], out=B[n])

def cases(c):
    # a<p forces all occupied ranks above c/2. There T[c-i] <= (b-q)/2,
    # so the family is contained in the product of its X+Z projection
    # (p-intersecting by the R path) and the constant Y ball (q-union).
    # The b<q case is dual, and both deficiencies together force emptiness.
    for a in range(2,N-c-1):
        for b in range(2,N-c-a+1):
            for p in range(2,min(a,b)+1):
                for q in range(p,b+1):
                    if p != q or a <= b:
                        yield a+b+c,p,q,a,b

def dp(batch,c,trace=False):
    n,p,q,a,b = np.array(batch,dtype=np.intp).T
    A,H = (a-p)[:,None],(b-q)[:,None]
    D = None
    hist = []
    for i in range(c//2,-1,-1):
        j = c-i
        u = np.arange(j-i+1)[None,:]
        def vol(m,x):
            return L[m[:,None],np.clip(1+x//2,0,N+1)]
        al,bh = vol(a,A-u),vol(b,H+u)
        S = al[:,:,None]*bh[:,None,:]
        if i!=j:
            ah,bl = vol(a,A+u),vol(b,H-u)
            S += ah[:,:,None]*bl[:,None,:]
        S *= comb(c,i)
        if D is not None:
            rows,k,_ = D.shape
            V = np.zeros((rows,k+2,k),dtype=np.int64)
            for s in range(3):
                np.maximum(V[:,s:s+k],D,out=V[:,s:s+k])
            W = np.zeros_like(S)
            for s in range(3):
                np.maximum(W[:,:,s:s+k],V,out=W[:,:,s:s+k])
            S += W
        D = S
        if trace:
            hist.append(D[0].copy())
    if trace:
        return hist
    # Terminal zero deviation implies that path was constant at every rank.
    return D.max(axis=(1,2)),np.maximum(D[:,0,:].max(axis=1),D[:,:,0].max(axis=1))

def witness(row,c):
    n,p,q,a,b = row
    hist = dp([row],c,True)
    u,v = map(int,np.unravel_index(hist[-1].argmax(),hist[-1].shape))
    R,T = [0]*(c+1),[0]*(c+1)
    for i in range(c//2+1):
        j=c-i
        R[i],R[j]=a-p-u,a-p+u
        T[i],T[j]=b-q-v,b-q+v
        if i<c//2:
            P=hist[-2-i]
            _,u,v=max((P[s,t],s,t) for s in range(max(0,u-2),min(u+1,len(P)))
                                  for t in range(max(0,v-2),min(v+1,len(P))))
    x=[min(a,s//2) for s in R]
    y=[min(b,t//2) for t in reversed(T)]
    active=[i for i in range(c+1) if min(x[i],y[i])>=0]
    size=sum(comb(c,i)*sum(comb(a,k) for k in range(x[i]+1))*
             sum(comb(b,k) for k in range(y[i]+1)) for i in active)
    mi=min(max(0,a-x[i]-x[j])+max(0,i+j-c) for i in active for j in active)
    mo=min(max(0,b-y[i]-y[j])+max(0,c-i-j) for i in active for j in active)
    prods=[(int(K[m,p])*int(K[n-m,q]),m) for m in range(p,n-q+1)]
    prod=max(prods)[0]
    assert size==int(hist[-1].max()) and mi>=p and mo>=q and size>prod
    return (row,c,R,T,size,mi,mo,prod,[m for z,m in prods if z==prod])

def scan():
    totals = np.zeros(7,dtype=np.int64)
    nearest_joint = None
    first_joint = None
    for c in range(13,N-3):
        counts=np.zeros_like(totals)
        for batch in batched(cases(c),min(512,160000//(c+1)**2)):
            n,p,q,a,b=np.array(batch,dtype=np.intp).T
            s,flat=dp(batch,c)
            z=B[n,p,q]
            ends=np.maximum(K[a,p]*K[b+c,q],K[a+c,p]*K[b,q])
            if np.any(s>z):
                k=int(np.flatnonzero(s>z)[0])
                print("WIN row=(n,p,q,a,b),c,2R,2T,size,minI,minO,B,splits:",
                      witness(batch[k],c),flush=True)
                return
            joint=s>flat
            even=((a-p)%2==0)&((b-q)%2==0)
            counts += [len(batch),np.sum(s==z),np.sum(s>ends),np.sum(joint),
                       np.sum(joint&even),np.sum(joint&(s==z)),np.sum(joint&(s==ends))]
            for k in np.flatnonzero(joint):
                item=(batch[k],c,int(s[k]),int(flat[k]),int(z[k]),int(ends[k]))
                if first_joint is None or item<first_joint:
                    first_joint=item
                if nearest_joint is None or item[2]*nearest_joint[4]>nearest_joint[2]*item[4]:
                    nearest_joint=item
        totals+=counts
        if c in (13,20,30,40,46):
            print("through c",c,"cumulative:",totals.tolist(),flush=True)
    print("counts: tested, tie B, beat endpoints, need both nonconstant,",
          "need both with even base slacks, need both and tie B, need both and tie endpoint")
    print(totals.tolist())
    print("first joint gain ((n,p,q,a,b),c,DP,best one-flat,B,best endpoint):",first_joint)
    print("nearest joint gain to B:",nearest_joint)
    if nearest_joint:
        print("nearest joint ratio:",Fraction(nearest_joint[2],nearest_joint[4]))

scan()
```
