```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,time,numpy as np
@memo(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def calc(a,B):
    h=[]
    for i,b in enumerate(B):
        if i==0:h.append([1]);continue
        r=a[i];D=[0]*(r+2)
        for j,c in b:
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(h[j]):
                v=c*t;D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1):D[k]+=D[k-1]
        h.append(D[:r+1])
    v=h[-1][:]
    for j,c in B[-1]:
        for k,t in enumerate(h[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    d=len(v)-2;g=[]
    assert v[0]==0 and v[1:]==v[:0:-1]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def get(r,n,q,s,R,af):
    nums=[0]+[(q**(i-1) if af else (q**i-1)//(q-1)) for i in [*range(1,r),n]]
    W=[[1 if j in (0,i) else (q**(N-j)*ga(N-1,j-1,q) if af else ga(N,j,q)) for j in range(i+1)] for i,N in enumerate([*range(r),n])]
    counts=[]
    for i,N in enumerate(nums):
        counts.append([comb(N,t)-sum(W[i][j]*counts[j][t] for j in range(i)) for t in range(R)])
    # Free flats: subsets of size t and original nullity <s; count them inside rank-i flat of original.
    L=[('b',t) for t in range(min(R,r+s))]+[('h',i) for i in range(1,r) if i+s<R and nums[i]-i>=s]+[('h',r)]
    a=[t if b=='b' else (R if t==r else t+s) for b,t in L];B=[]
    for ix,(b,i) in enumerate(L):
        row=[]
        for jx,(c,j) in enumerate(L):
            if a[jx]>=a[ix]:continue
            if b=='b':v=comb(i,j) if c=='b' else 0
            elif c=='h':v=W[i][j] if j<i else 0
            else:v=sum(W[i][k]*counts[k][j] for k in range(max(0,j-s+1),min(j,i)+1))
            if v:row.append((jx,v))
        B.append(row)
    return calc(a,B)
def metric(g):
    if len(g)<3:return 1
    d=len(g)-1;R=np.roots([exp(log(v)+(log(g[0])-log(g[-1]))/d*i-log(g[0])) for i,v in enumerate(g)][::-1])
    if max(abs(x.imag/x) for x in R)>1e-5:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
best=2;start=time.monotonic();random.seed(855)
for it in range(30000):
    r=random.randint(2,16);n=r+random.choice([0,0,1,3,7]);s=random.randint(1,12)
    if r+s<5:continue
    q=random.choice([2,4,7,16,64,256,1024]);R=random.randint(5,min(22,r+s));af=random.randrange(2)
    if (q**(n-1) if af else (q**n-1)//(q-1))<r+s:continue
    args=r,n,q,s,R,af
    g=get(*args);v=metric(g)
    if v<best:best=v;arg=args
    if v<0:
        import sympy as sp
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        if p.count_roots(-sp.oo,0)<p.degree():print("counterexample",args,g,flush=True);break
    if time.monotonic()-start>230:break
print("best",best,arg,it)
```
