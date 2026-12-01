```python
from math import comb,log,exp
from functools import lru_cache
import random,numpy as np,time
@lru_cache(None)
def ga(n,k,q):
    if k<0 or k>n:return 0
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# PG(h-1,q) at infinity, together with a selected affine point set S.
# R[i] = rank of an affine-flat type of S; L[i,j] = subflat count.
def compute(R,L,h,q,cap):
    @lru_cache(None)
    def row(h,i,cap):
        ans=[]
        for j in range(min(h,cap-1)+1):ans.append((j,0,ga(h,j,q)))
        if not i:return ans
        for t in range(min(h+1,cap-1)):
            # affine t-flats intersecting S; incidence inversion on the
            # nonempty flats of the restriction S.
            c=[L[i][j]*ga(h-R[j]+1,t-R[j]+1,q) if j<=i and R[j]<=t+1 else 0 for j in range(i+1)]
            for j in range(i,0,-1):
                if not c[j]:continue
                ans.append((t,j,c[j]))
                for k in range(1,j):c[k]-=c[j]*L[j][k]
        return ans
    @lru_cache(None)
    def F(h,i):
        r=h+bool(i)
        if not r:return (1,)
        f=[0]*(r+2)
        for t,j,m in row(h,i,r):
            gap=r-t-bool(j);w=m*(-1)**(gap+1)
            for k,v in enumerate(F(t,j)):f[k]+=w*v;f[k+gap+1]-=w*v
        a=0
        for k in range(r+1):a+=f[k];f[k]=a
        return tuple(f[:-1])
    hs=[0]*(cap+1)
    for t,j,m in row(h,len(R)-1,cap):
        gap=cap-t-bool(j);w=m*(-1)**(gap+1)
        for k,v in enumerate(F(t,j)):hs[k]+=w*v;hs[k+gap]-=w*v
    a=0
    for k in range(cap):a+=hs[k];hs[k]=a
    hs.pop();assert hs==hs[::-1]
    g=[]
    for k in range((cap+1)//2):
        g.append(hs[k])
        for a in range(cap-2*k):hs[k+a]-=g[-1]*comb(cap-1-2*k,a)
    F.cache_clear();row.cache_clear()
    return g
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(67);best=1;ct=0
for it in range(3500):
    h=rr.randint(4,16);r=rr.randint(1,h+1);q=rr.choice([4,16,256,65536,2**32])
    kind=rr.choice(['U','A','P']);cap=rr.randint(5,h+1)
    if kind=='U':
        n=rr.choice([r,r+1,max(r,q//2),max(r,q-1)])
        L=[[comb(n if i==r else i,j) for j in range(i)]+[1] for i in range(r+1)]
    else:
        n=rr.choice([v for v in [2,4,16,256,q] if v<=q])
        if kind=='P' and n**r>q:continue
        L=[[1]+[(n**(i-j)*ga(i-1,j-1,n) if kind=='A' else ga(i,j,n)) for j in range(1,i+1)] for i in range(r+1)]
    g=compute(list(range(r+1)),L,h,q,cap);v=score(g);ct+=1
    if v<best:best=v;ex=h,r,q,kind,n,cap,g
    if v<0:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
