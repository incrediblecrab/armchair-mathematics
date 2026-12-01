```python
from math import comb,log
from functools import cache
import numpy as np, sympy as sp, random, time
z=sp.Symbol("z");rng=random.Random(92173)
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    if k<0 or k>n:return 0
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def K(d):return tuple((-1)**(d+1+i)*comb(d-i,i) for i in range(d//2+1))
def calc(R,row):
    f=[0]*(R//2+1)
    for i,g,c in row:
        for j,b in enumerate(g):
            for k,v in enumerate(K(R-i)):f[j+k]+=c*b*v
    return tuple(f)
@cache
def fg(r,n,q):
    return calc(r,[(i,fg(i,i,q),G(n,i,q)) for i in range(r)]) if r else (1,)
@cache
def hg(r,n,q):
    row=[(i,fg(i,i,q),G(n,i,q)) for i in range(r)]
    return calc(r+1,row+[(r,fg(r,n,q),1)])[1:]
def score(g):
    if len(g)==3:return 4*g[0]*g[2]/g[1]**2
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-6*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
best={};t0=time.time()
for it in range(50000):
    r=rng.randrange(5,19);k=r+rng.randrange(7);m=k+rng.randrange(6);q=rng.choice([2,4,13,257,65537])
    n=m+k;j=r-1
    N=G(n,j,q);C=G(k,j,q)
    maxL=q**(m*j); bound=N//C
    L=rng.choice([1,maxL,maxL//2,maxL*(q-1)//q,maxL*rng.randrange(q)//q,bound,bound-1,(bound+maxL)//2])
    if L>maxL and it%2==0:continue
    a,b,c=hg(r,n,q),fg(j,k,q),fg(j,j,q)
    g=tuple(a[i]+L*(b[i]-C*c[i]) for i in range(len(a)))
    v=score(g)
    if v>1:print('FOUND',r,k,m,q,L,L<=maxL,g,flush=True);break
    if r not in best or v>best[r][0]:best[r]=(v,k,m,q,L<=maxL)
    if time.time()-t0>235:break
print(it+1,best)
```
