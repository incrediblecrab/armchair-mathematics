```python
from math import comb, gcd
import numpy as np
from scipy.optimize import linprog
from collections import Counter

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
        p=4*(v-11*s+35)-3*k
        q=-8*(v-9*s+21)+3*k
        a=np.column_stack((k,p,q,32-k-p-q))
        for d in range(3,n//2+1):
            b=32*C(n,d)
            h=b-a@np.array([K(n,d,j) for j in J])
            a=a[(h>=0)&(h<=2*b)&(h%64==0)]
        out.extend([a,-a])
    return np.concatenate(out)
def candidates(n,a,cat,cap):
    # Each row u is the profile at a one-bit flip. delta=a-u.
    k,p,q,z=a
    D=k-cap
    m=max(0,2*D)
    u=cat[(cat[:,0]>=max(k-64,k-(2*k-(n-1)*m)))&(cat[:,0]<=k-m)]
    w=k-u[:,0]
    h=p-u[:,1]
    u=u[(h<=-(n-1)*D)&(h>=(n-1)*(D-w))&(h>=(n-1)*D-2*k+w)]
    for d in range(n):
        U=np.array([K(n-1,d,j) for j in J])
        V=np.array([K(n-1,d,j-1) for j in J])
        b=64*C(n-1,d)
        v=b-a@(U+V)-u@(U-V)
        u=u[(v>=0)&(v<=2*b)&(v%128==0)]
    return a-u
def separator(delta,tar,n):
    if not len(delta):return 'empty'
    # The origin must be in conv{n*delta_i - tar}; constraint generation.
    X=n*delta-tar
    S=[0]
    for _ in range(100):
        R=linprog(np.zeros(4),A_ub=-X[S],b_ub=-np.ones(len(S)),
                  bounds=[(None,None)]*4,method='highs')
        if not R.success:return None
        h=R.x
        w=np.rint(10**7*h/max(abs(h))).astype(np.int64)
        if (X@w).min()>0:return tuple(w//gcd(*map(int,w)))
        i=int(np.argmin(X@h))
        if i in S:return None
        S.append(i)
    return None

caps={10:70,11:76,12:78,13:79,14:83,15:84,16:84}
for n,low in [(11,76),(12,78),(13,79),(14,82),(15,82),(16,85),(17,85)]:
    cat=catalog(n)
    cc=caps[n-1]
    top=min(cc*n//(n-1),int(cat[:,0].max()))
    cand=cat[(cat[:,0]>=low)&(cat[:,0]<=top)]
    stats=Counter();examples=[]
    for a in cand:
        dr=candidates(n,a,cat,cc)
        sep=separator(dr,2*J*a,n)
        tag='empty' if sep=='empty' else 'separated' if sep is not None else 'survives'
        stats[(int(a[0]),tag)]+=1
        if tag=='survives' and len(examples)<2:examples.append((a.tolist(),len(dr)))
    surv=[k for k,t in stats if t=='survives']
    caps[n]=min(caps.get(n,84),max(surv+[low-1]))
    print(n,'parent cap',cc,'counts',sorted(stats.items()),'examples',examples,flush=True)
```
