```python
from pathlib import Path
import math, random, itertools
from functools import lru_cache
import numpy as np
from math import comb

# Keep this run self-contained; do not rely on the previous import.
@lru_cache(None)
def gb(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def init(r,Z):
    r=np.array(r,int); z=np.array(Z,object)
    v=np.eye(len(r),dtype=object)
    for i in range(1,len(r)):
        v[i,:i]=-z[i,:i]@v[:i,:i]
    return r,z,v
def one(t,r,n):
    def entry(i,j):
        if j>i:return 0
        if t=='U':return comb(n if i==r and j<r else i,j)
        if t=='P':return gb(i,j,n)
        return 1 if j==0 else n**(i-j)*gb(i-1,j-1,n)
    return init(range(r+1),[[entry(i,j) for j in range(r+1)] for i in range(r+1)])
def prod(A,B):
    r,z,v=A;s,y,u=B
    return (r[:,None]+s).flatten(),np.kron(z,y),np.kron(v,u)
def trunc(A,d):
    r,z,v=A
    if r[-1]==d:return A
    I=list(np.where(r<d)[0])+[len(r)-1]; ix=np.ix_(I,I)
    r=r[I];r[-1]=d
    z=z[ix];v=v[ix];v[-1,:-1]=-z[-1,:-1]@v[:-1,:-1]
    return r,z,v
def cone(A,k,q):
    r,z,v=A
    s=(np.arange(k+1)[:,None]+r).flatten()
    m=len(r); zz=np.zeros((len(s),len(s)),object); vv=zz.copy()
    for a in range(k+1):
        for i in range(a+1):
            d=a-i; ix=np.s_[a*m:(a+1)*m,i*m:(i+1)*m]
            f=gb(a,i,q)
            zz[ix]=z*np.array([f*q**(d*int(t)) for t in r],object)
            vv[ix]=v*np.array([[(-1)**d*f*q**(d*(d-1)//2+d*int(t))] for t in r],object)
    return s,zz,vv
def calc(A):
    r,z,v=A; H=[]
    for i,t in enumerate(r):
        t=int(t);h=[int(v[i,0])*(-1)**t]+[0]*max(t-1,0)
        ranks={}
        for j in np.flatnonzero(v[i,:i]):
            u=int(r[j]); delta=t-u
            if delta<2:continue
            w=v[i,j]*(-1)**delta
            a=ranks.setdefault(u,[0]*max(u,1))
            for k,c in enumerate(H[j]):a[k]+=w*c
        for u,a in ranks.items():
            for j,c in enumerate(a):
                for k in range(1,t-u):h[j+k]+=c
        H.append(h)
    h=H[-1]; d=len(h)-1; g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return h,g
def score(g):
    if len(g)<3:return 1.
    if min(g)<=0:return -100.
    # Rescale variable to balance the extreme coefficients.
    s=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    rt=np.roots([math.exp(math.log(c)-math.log(g[0])+j*s) for j,c in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/abs(rt))>1.e-6:return -float(max(abs(rt.imag)/abs(rt)))
    a=sorted(-rt.real)
    return min(a[j+1]/a[j]-1 for j in range(len(a)-1))
A=cone(one('U',4,7),2,11)
print("Sanity checks:",calc(one('U',3,4)),np.array_equal(A[2],init(*A[:2])[2]))
rng=random.Random(926); best={}
for it in range(2100):
    d=rng.randint(5,12); j=rng.randint(2,d)
    t=rng.choice('UPA'); q=rng.choice([2,5,31,1009,65537])
    n=rng.choice([j,j+2,2*j,10*j,10**5]); b=n if t=='U' else q
    A=one(t,j,b); desc=[(t,j,b)]
    for k in range(rng.randint(1,3)):
        u=rng.randint(1,max(2,d-j+2))
        if len(A[0])*(u+1)>90:break
        n=rng.choice([u,u+3,10*u,10**7])
        t=rng.choice('CUPA')
        # Cone only candidates in the same characteristic/field; for general
        # uniform constituents representability would need separate verification.
        b=n if t=='U' else q
        A=cone(A,u,b) if t=='C' else prod(A,one(t,u,b))
        desc.append((t,u,b)); j=min(d,j+u); A=trunc(A,j); desc.append(('T',j))
    if j<5:continue
    h,g=calc(A); a=score(g)
    if a<best.get(j,(float('inf'),))[0]:best[j]=a,desc,g
    if a<0:break
for j,(a,b,g) in sorted(best.items()):print(j,round(a,6),b,g if a<0 else '')
```

