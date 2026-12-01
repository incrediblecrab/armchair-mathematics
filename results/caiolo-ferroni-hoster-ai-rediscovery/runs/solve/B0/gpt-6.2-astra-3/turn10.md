```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,time,numpy as np
@memo(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def calc(a,B):
    fs=[]
    for i,b in enumerate(B):
        if i==0:fs.append([1]);continue
        r=a[i];D=[0]*(r+2)
        for j,c in b:
            d=r-a[j];c*=(-1)**(d+1)
            for k,t in enumerate(fs[j]):
                v=c*t;D[k]+=v;D[k+d+1]-=v
        for k in range(1,r+1):D[k]+=D[k-1]
        fs.append(D[:r+1])
    v=fs[-1][:]
    for j,c in B[-1]:
        for k,t in enumerate(fs[j]):v[k]+=(-1)**(a[-1]-a[j])*c*t
    d=len(v)-2;g=[]
    assert v[0]==0 and v[1:]==v[:0:-1]
    for j in range(d//2+1):g.append(v[j+1]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return g
def get(c,l,s,h,q,p,r,delc,e):
    # left side trunc PG(c+l,q) at h, right side PG(c+s,p).
    L=[]
    for i in range(c+1):
        for j in range(l+1):
            dt=(h if (i,j)==(c,l) else i+j)
            if dt>=h and (i,j)!=(c,l):continue
            for k in range(s+1):
                if delc and i and j==k==0:continue
                for t in range(min(r-dt-k-1,e)+1):
                    L.append((dt+k+t,i,j,k,t))
    assert h>c and l>=1
    L.sort()
    L.append((r,c,l,s,e))
    return calc([d for d,*_ in L],[[(ix,B) for ix,(D,I,J,K,T) in enumerate(L) if D<d and I<=i and J<=j and K<=k and T<=t and (B:=G(i,I,q)*G(j,J,q)*q**((i-I)*J)*G(k,K,p)*p**((i-I)*K)*comb(t,T))] for d,i,j,k,t in L])
def metric(g):
    d=len(g)-1;R=np.roots([exp(log(v)+(log(g[0])-log(g[-1]))/d*i-log(g[0])) for i,v in enumerate(g)][::-1])
    if max(abs(x.imag/x) for x in R)>1e-6:return -max(abs(x.imag/x) for x in R)
    z=sorted(abs(x) for x in R)
    return min((v-u)/v for u,v in zip(z,z[1:]))
best=2;start=time.monotonic();random.seed(951)
for it in range(30000):
    c=random.randint(1,8);l=random.randint(1,8);s=random.randint(1,8)
    h=random.randint(c+1,c+l);e=random.choice([0,0,0,1,1,2,4,50]);q=random.choice([2,4,16,64,256,1024,65536]);p=q if c>1 else random.choice([2,4,16,256,65536])
    if h+s+e<5:continue
    r=random.randint(5,min(h+s+e,16));dc=random.randrange(2)
    if (c*l*s*min(e+1,r))>550:continue
    args=c,l,s,h,q,p,r,dc,e
    g=get(*args);v=metric(g)
    if v<best:best=v;arg=args
    if v<0:
        import sympy as sp
        x=sp.Symbol("x");pol=sp.Poly.from_list(g[::-1],x)
        if pol.count_roots(-sp.oo,0)<pol.degree():print("candidate",args,g,flush=True);break
    if time.monotonic()-start>235:break
print("best",best,arg,it)
```
