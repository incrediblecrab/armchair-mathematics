```python
from math import comb,log,exp,prod
from functools import lru_cache
import random,numpy as np
def engine(q,mode):
    Q=q*q
    @lru_cache(None)
    def ga(n,k):
        return 1 if k==0 or k==n else ga(n-1,k-1)+Q**k*ga(n-1,k)
    def unit(n):return q**comb(n,2)*prod(q**i-(-1)**i for i in range(1,n+1))
    @lru_cache(None)
    def iso(n,k):
        if k==0:return 1
        if n<2*k:return 0
        lines=(q**n-(-1)**n)*(q**(n-1)-(-1)**(n-1))//(Q-1)
        return lines*iso(n-2,k-1)*(Q-1)//(Q**k-1)
    @lru_cache(None)
    def row(n,e,r):
        out={}
        for d in range(e+1):
            for a in range(min(n//2+1,r-d)):
                for k in range(min(n-2*a+1,r-d-a)):
                    if mode=='iso' and k==1 or mode=='non' and k==0 and a+d:continue
                    c=ga(e,d)*Q**((n*0+e-d)*(a+k))*iso(n,a)*(unit(n-2*a)//(unit(k)*unit(n-2*a-k)))
                    tag=k,a+d;out[tag]=out.get(tag,0)+c
        return out
    @lru_cache(None)
    def F(n,e):
        r=n+e
        if not r:return (1,)
        f=[0]*(r+2)
        for (z,d),m in row(n,e,r).items():
            gap=r-z-d;w=m*(-1)**(gap+1)
            for k,v in enumerate(F(z,d)):f[k]+=w*v;f[k+gap+1]-=w*v
        a=0
        for k in range(r+1):a+=f[k];f[k]=a
        return tuple(f[:-1])
    def gam(n,e,r):
        h=[0]*(r+1)
        for (z,d),m in row(n,e,r).items():
            gap=r-z-d;w=m*(-1)**(gap+1)
            for k,v in enumerate(F(z,d)):h[k]+=w*v;h[k+gap]-=w*v
        a=0
        for k in range(r):a+=h[k];h[k]=a
        h.pop(); assert h==h[::-1]
        g=[]
        for k in range((r+1)//2):
            g.append(h[k])
            for j in range(r-2*k):h[k+j]-=g[-1]*comb(r-1-2*k,j)
        return g
    return gam
def score(g):
    z=(log(g[0])-log(g[-1]))/(len(g)-1)
    w=np.roots([exp(log(v)-log(g[0])+k*z) for k,v in enumerate(g)][::-1])
    if max(abs(x.imag)/abs(x) for x in w)>1e-6:return -1
    a=sorted(-x.real for x in w)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
rr=random.Random(631);best=1;ct=0
for q in [2,3,7,31,257,65537]:
    for mode in ['iso','non']:
        gam=engine(q,mode)
        for it in range(140):
            n=rr.randrange(2,15);e=rr.randrange(8)
            if n+e<5:continue
            r=rr.randint(5,n+e);g=gam(n,e,r);v=score(g);ct+=1
            if v<best:best=v;ex=n,e,r,q,mode,g
            if v<0:break
        if best<0:break
    if best<0:break
print("searched",ct,"closest",best,ex[:-1])
if best<0:print(ex[-1])
```
