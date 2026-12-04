```python
from math import comb, lcm
from fractions import Fraction as Q
from collections import Counter
import numpy as np

def profiles(n):
    # For degree at most five, N_k / C(n,k) is a polynomial in k
    # of degree at most five. Interpolate from the six smallest layers.
    J=(0,1,2,n-2,n-1,n)
    rows=[]
    for k in range(n+1):
        row=[]
        for i in J:
            v=Q(comb(n,k),comb(n,i))
            for j in J:
                if i!=j: v*=Q(k-j,i-j)
            row.append(v)
        rows.append(row)
    den=lcm(*(c.denominator for r in rows for c in r))
    M=np.array([[int(c*den) for c in r] for r in rows],dtype=np.int64)
    cap=np.array([comb(n,k) for k in range(n+1)],dtype=np.int64)
    uv=np.indices((comb(n,2)+1,)*2).reshape(2,-1).T
    mid=uv@M[:,2:4].T
    out=[]
    for a in range(2):
        for b in range(n+1):
            for c in range(n+1):
                for d in range(2):
                    y=mid+(a*M[:,0]+b*M[:,1]+c*M[:,4]+d*M[:,5])
                    ok=np.all((y>=0)&(y<=den*cap)&(y%den==0),axis=1)
                    if np.any(ok): out.append(y[ok]//den)
    return np.vstack(out)

def power(N):
    n=N.shape[1]-1
    T=np.array([[(-1)**(j-k)*comb(n-k,j-k) if j>=k else 0
                 for j in range(n+1)] for k in range(n+1)],dtype=np.int64)
    A=N@T
    assert not np.any(A[:,6:])
    return A[:,:6]

def bern(A,d):
    B=np.array([[comb(i,j)*(60//comb(d,j)) if i>=j else 0 for i in range(d+1)]
                for j in range(d+1)],dtype=np.int64)
    return A@B

def split(a):
    d=len(a)-1; l=[]; r=[]
    for i in range(d+1):
        l.append(a[0]<<(d-i)); r.append(a[-1]<<(d-i))
        a=[x+y for x,y in zip(a,a[1:])]
    return l,r[::-1]

def diagOK(h,v,scale=60,depth=0):
    if (min(h)>=0 and max(h)>0) or (max(h)<=0 and min(h)<0): return True
    if max(map(abs,v))**2<=5*scale**2: return True
    if depth==32: return False
    a,b=split(h); c,d=split(v); scale*=16
    if a[-1]==0 and c[-1]**2>5*scale**2: return False
    return diagOK(a,c,scale,depth+1) and diagOK(b,d,scale,depth+1)

for n in (10,11,12):
    N=profiles(n); A=power(N)
    keys=Counter(A[:,-1].tolist())
    print(n,"integral profiles",len(N),"cofactor pairs with matching top level",
          sum(v*v for v in keys.values()),flush=True)
    if n==12:
        H=bern(A,5)-np.arange(6)*12
        V=bern(A[:,1:]*np.arange(1,6),4)
        possible=np.flatnonzero(~(((H.min(1)>=0)&(H.max(1)>0))|
                                 ((H.max(1)<=0)&(H.min(1)<0))))
        bad=[j for j in possible if not diagOK(H[j].tolist(),V[j].tolist())]
        print("not immediately root-free",len(possible),"diagonal leads",len(bad),
              "examples",[(N[i].tolist(),A[i].tolist()) for i in bad[:3]],flush=True)
```
