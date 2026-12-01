```python
from math import comb, log, exp
from functools import cache
import random,time,numpy as np
from sympy import Poly, symbols, oo
x=symbols('x')
def C(n,k):return comb(n,k) if 0<=k<=n else 0
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def gp(d):return tuple((-1)**i*C(d-i,i) for i in range(d//2+1))
def calc(r,row):
    c=[0]*(r//2+1)
    for s,f,v in row:
        d=r-s;v*=(-1)**(d+1)
        for i,b in enumerate(f):
            for j,a in enumerate(gp(d)):c[i+j]+=a*b*v
    return tuple(c)
@cache
def bf(r):return calc(r,[(i,bf(i),C(r,i)) for i in range(r)]) if r else (1,)
def compute(r,n,q,kind,k,m): # k free coextensions, m parallel copies per original point
    def w(h,i):
        if i==0 or i==h:return 1
        H=n if h==r else h
        if kind=='B':return C(H,i)
        if kind=='P':return G(H,i,q)
        return q**(H-i)*G(H-1,i-1,q)
    def pts(h):
        if not h:return 0
        if h==1:return m
        return m*w(h,1)
    sets=[];Fs=[]
    for h in range(r+1):
        wt=[w(h,i) for i in range(h)]
        a=[C(pts(h),s) for s in range(h+k)]
        for i,v in enumerate(wt):
            for s,z in enumerate(sets[i]):a[s]-=v*z
        sets.append(a)
        N=[0]*(h+k)
        for i in range(h+1):
            v=wt[i] if i<h else 1
            for s,b in enumerate(sets[i]):
                for t in range(min(k-1,k-1+i-s)+1):
                    N[s+t]+=v*b*C(k,t)
        row=[(i,bf(i),v) for i,v in enumerate(N) if v]+[(i+k,Fs[i],wt[i]) for i in range(h)]
        f=calc(h+k,row);Fs.append(f)
    return calc(r+k+1,row+[(r+k,f,1)])[1:]
def score(g):
    if len(g)<3:return 0
    if len(g)==3:return 4*(g[0]*g[2])/(g[1]**2)
    a=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(min(650,log(v)-log(g[0])+i*a)) for i,v in enumerate(g)][::-1])
    if max(abs(z.imag))>1.e-6:
        p=Poly.from_list(g[::-1],x).sqf_part()
        if p.count_roots(-oo,0)<p.degree():return 2
    z=sorted(abs(z))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(z,z[1:]) if v)
random.seed(134)
best={};t0=time.time()
for it in range(12000):
    r=random.randrange(2,12);k=random.randrange(1,8)
    kind=random.choice('BPA');n=r+random.choice([0,0,1,2,4,8]);q=random.choice([2,4,17,257])
    m=random.choice([1,1,2,4,19,301,100003])
    p=(r,n,q,kind,k,m);g=compute(*p);v=score(g)
    if v>=1.00000000001:print('FOUND',p,g,flush=True);break
    R=r+k
    if R not in best or best[R][0]<v:best[R]=(v,p)
    if time.time()-t0>235:break
print(it+1,best)
```
