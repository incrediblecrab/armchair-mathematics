```python
from functools import cache
from collections import Counter
from math import comb,log,gcd
import random,time,numpy as np,sympy as sp

# Types: Boolean, projective, affine, truncation, free product, product with Boolean.
def B(n):return ('B',n)
def geom(c,n,q):return B(n) if n<2 or q==1 else (c,n,q)
def R(t):return t[1]
def T(t,r):return t if R(t)<=r else B(r) if r<=1 else ('T',r,t)
def F(a,b):return a if not R(b) else b if not R(a) else D(a,R(b)) if b[0]=='B' else ('F',R(a)+R(b),a,b)
def D(a,k):return a if k==0 else B(R(a)+k) if a[0]=='B' else D(a[2],a[3]+k) if a[0]=='D' else ('D',R(a)+k,a,k)
@cache
def G(n,k,q):return 1 if k==0 or k==n else G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def N(t):
    c,r,*v=t
    if c=='B':return r
    if c=='P':return (v[0]**r-1)//(v[0]-1)
    if c=='A':return v[0]**(r-1)
    if c=='F':return N(v[0])+N(v[1])
    if c=='D':return N(v[0])+v[1]
    if c=='T':return N(v[0])
@cache
def span(t,k):
    if k<R(t) or k>N(t):return 0
    return comb(N(t),k)-sum(m*span(u,k) for u,m in down(t).items() if u!=t)
@cache
def down(t):
    c,r,*v=t
    if c=='B':return {B(j):comb(r,j) for j in range(r+1)}
    if c=='P':return {geom(c,j,v[0]):G(r,j,v[0]) for j in range(r+1)}
    if c=='A':return {B(0):1,**{geom(c,j,v[0]):v[0]**(r-j)*G(r-1,j-1,v[0]) for j in range(1,r+1)}}
    if c=='T':return {**{u:m for u,m in down(v[0]).items() if R(u)<r},t:1}
    l=Counter()
    if c=='D':
        a,k=v
        for u,m in down(a).items():
            for j in range(k+1): l[D(u,j)]+=m*comb(k,j)
    if c=='F':
        a,b=v
        for w,n in down(b).items():l[F(a,w)]+=n
        for u,m in down(a).items():
            d=R(a)-R(u)
            if d==0:continue
            for w,n in down(b).items():
                for j in range(R(w),min(R(w)+d,N(w)+1)):
                    z=span(w,j)
                    if z:l[D(u,j)]+=m*n*z
    assert l[t]==1
    return dict(l)
@cache
def aug(t):
    r=R(t)
    if not r:return (1,)
    p=[0]*(r+1)
    for u,m in down(t).items():
        d=r-R(u)
        if not d:continue
        for i,b in enumerate(aug(u)):
            z=m*(-1)**(1+d)*b
            for j in range(i,i+d+1):p[j]+=z
    return tuple(p)
def calc(t,r):
    p=[0]*r
    for u,m in down(t).items():
        d=r-R(u)
        if d<=0:continue
        for i,b in enumerate(aug(u)):
            z=m*(-1)**(1+d)*b
            for j in range(i,i+d):p[j]+=z
    assert p==p[::-1]
    g=[]
    for i in range((r+1)//2):
        a=p[i];g.append(a)
        for j in range(r-2*i):p[i+j]-=a*comb(r-1-2*i,j)
    return g
x=sp.Symbol("x")
def chk(g):
    ls=np.array(list(map(log,g)));d=len(g)-1
    z=np.roots(np.exp(ls-ls[0]+np.arange(d+1)*(ls[0]-ls[-1])/d)[::-1])
    if max(abs(u.imag/u) for u in z)>1e-5:
        B=sp.Poly.from_list([a//gcd(*g) for a in g[::-1]],x).sqf_part()
        if B.count_roots(-sp.oo,0)<B.degree():return -1
    zz=sorted(map(abs,z));return min(b/a-1 for a,b in zip(zz,zz[1:]))
random.seed(38479);start=time.monotonic();ct=0;best={}
def gen(k):
    if k<4 or random.random()<.54:
        return geom(random.choice('PA'),k,random.choice([1,2,7,31,1009]))
    if random.random()<.17:return T(gen(k+random.randint(1,3)),k)
    i=random.randint(1,k-1)
    return F(gen(i),gen(k-i))
while time.monotonic()-start<225:
    k=random.randint(5,19)
    i=random.randrange(1,k)
    t=F(gen(i),gen(k-i))
    for r in set([k,random.randint(5,k)]):
        g=calc(t,r);m=chk(g);ct+=1
        if m<0: print('FOUND',t,r,g,flush=True);raise SystemExit
        if m<best.get(r,(999,))[0]:best[r]=(m,t)
    if ct%73<2:
        for f in (down,span,aug,N):f.cache_clear()
print(ct)
for r,(m,t) in sorted(best.items()):print(r,round(m,5),t)
```
