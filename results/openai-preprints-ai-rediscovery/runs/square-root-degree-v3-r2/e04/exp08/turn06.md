```python
from math import comb, gcd
from collections import Counter
import numpy as np
from scipy.optimize import linprog

J=np.array([1,3,5,7],dtype=np.int64)
def C(n,k):return comb(n,k) if 0<=k<=n else 0
def K(n,d,j):return sum((-1)**i*C(j,i)*C(n-j,d-i) for i in range(j+1))
def catalog(n):
    top=sum(C(n,s)*abs(n-2*s)*32 for s in range(n+1))//2**n
    k,t=np.meshgrid(np.arange(-top,top+1),np.arange(C(n,2)+1))
    k,t=k.ravel(),t.ravel()
    out=[]
    for s in range(n+1):
        v=(n-1)*s-t
        p=4*(v-11*s+35)-3*k; q=-8*(v-9*s+21)+3*k
        a=np.column_stack((k,p,q,32-k-p-q))
        for d in range(3,n//2+1):
            b=32*C(n,d); h=b-a@np.array([K(n,d,j) for j in J])
            a=a[(h>=0)&(h<=2*b)&(h%64==0)]
        out.extend([a,-a])
    a=np.concatenate(out)
    return a[np.argsort(a[:,0])]
def keys(a):
    assert (abs(a)<16000).all() and (abs(a.sum(1))==32).all()
    return (((a[:,0]*32768+a[:,1])*32768+a[:,2])*2+(a.sum(1)>0))
def inside(a,idx):
    u=keys(a)
    return idx[np.minimum(len(idx)-1,np.searchsorted(idx,u))]==u
def rows(n,a,cat,cc):
    k,p,q,z=a;D=k-cc;m=max(-64,2*D)
    u=cat[(cat[:,0]>=max(k-64,k-2*k+(n-1)*m))&(cat[:,0]<=k-m)]
    w=k-u[:,0];h=p-u[:,1]
    u=u[(h<=-(n-1)*D)&(h>=(n-1)*(D-w))&(h>=(n-1)*D-2*k+w)]
    for d in range(n):
        U=np.array([K(n-1,d,j) for j in J])
        V=np.array([K(n-1,d,j-1) for j in J])
        b=64*C(n-1,d)
        v=b-a@(U+V)-u@(U-V)
        u=u[(v>=0)&(v<=2*b)&(v%128==0)]
    return a-u
def excluded(X):
    if not len(X):return True
    if np.any(X.min(0)>0) or np.any(X.max(0)<0):return True
    S=[0]
    for _ in range(64):
        R=linprog(np.zeros(X.shape[1]),A_ub=-X[S],b_ub=-np.ones(len(S)),
                  bounds=[(None,None)]*X.shape[1],method='highs')
        if not R.success:return False
        h=R.x; v=np.rint(10**7*h/max(abs(h))).astype(np.int64)
        if (X@v).min()>0:return True
        i=int(np.argmin(X@h))
        if i in S:return False
        S.append(i)
    return False
def anchor(n,a,d,child,index):
    # For fixed i the plus fold has profile b; the opposite fold
    # (flipping i, not j) has profile 2*a-d-b.
    u=a-d
    lo=u[0]+a[0]-child[-1,0]
    b=child[np.searchsorted(child[:,0],lo):]
    b=b[b.sum(1)==a.sum()]
    b=b[inside(a+u-b,index)]
    if not len(b):return False
    # q_l is 32 times the level-l sum containing both endpoints.
    q=np.cumsum(b[:,:3]-a[:3],axis=1)
    return not excluded(2*(n-1)*q-(J[1:]-1)*d[1:])
child=catalog(10)
child=child[abs(child[:,0])<=70]
for n,low in [(11,74),(12,76),(13,78),(14,81),(15,82),(16,85),(17,86)]:
    cc=int(child[-1,0]);idx=np.sort(keys(child))
    cat=catalog(n)
    top=min(cc*n//(n-1),int(cat[-1,0]))
    cand=cat[(cat[:,0]>=low)&(cat[:,0]<=top)]
    counts=Counter();keep=[];examples=[]
    for a in cand:
        dr=rows(n,a,cat,cc)
        if excluded(n*dr-2*J*a):
            counts[int(a[0]),'corner']+=1;continue
        dr=np.array([d for d in dr if anchor(n,a,d,child,idx)],dtype=np.int64).reshape(-1,4)
        if excluded(n*dr-2*J*a):
            counts[int(a[0]),'fold']+=1;continue
        keep.extend([a,-a]);counts[int(a[0]),'keep']+=1
        if len(examples)<2:examples.append((a.tolist(),len(dr)))
    child=cat[abs(cat[:,0])<=min(top,low-1)]
    if keep:child=np.concatenate([child,np.array(keep)])
    child=child[np.argsort(child[:,0])]
    print(n,'parent cap',cc,'cap',int(child[-1,0]),sorted(counts.items()),examples,flush=True)
    # Looking for a minimum winner: above-threshold profiles cannot be children.
    child=child[abs(child[:,0])<=84]
```
