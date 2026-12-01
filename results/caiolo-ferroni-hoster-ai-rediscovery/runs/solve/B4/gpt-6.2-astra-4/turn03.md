```python
from math import comb, log, exp
from collections import Counter
from functools import cache
import numpy as np, random, time
from sympy import Poly, symbols
x=symbols('x')
types=[()];ranks=[0];idx={():0}
def add(c,r):
    t=tuple(sorted((i,v) for i,v in c.items() if v))
    if t not in idx:
        idx[t]=len(types);types.append(t);ranks.append(r)
    i=idx[t];assert ranks[i]==r
    return i
def full(a):return (*types[a],(a,1))
@cache
def B(r):
    return add({B(i):comb(r,i) for i in range(r)},r) if r else 0
@cache
def pg(r,q):
    if not r:return 0
    c={};v=1
    for i in range(r):
        c[pg(i,q)]=v
        v=v*(q**(r-i)-1)//(q**(i+1)-1)
    return add(c,r)
@cache
def U(r,n):return add({B(i):comb(n,i) for i in range(r)},r) if r else 0
@cache
def prod(a,b):
    if a>b:return prod(b,a)
    if a==0:return b
    c=Counter()
    for i,v in full(a):
        for j,w in full(b):
            if (i,j)!=(a,b):c[prod(i,j)]+=v*w
    return add(c,ranks[a]+ranks[b])
@cache
def trunc(a,r):
    if ranks[a]==r:return a
    return add({i:v for i,v in types[a] if ranks[i]<r},r) if r else 0
@cache
def gp(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def accum(c,A,B,v):
    for i,x in enumerate(A):
        for j,y in enumerate(B):c[i+j]+=x*y*v
@cache
def fg(a):
    r=ranks[a]
    if not r:return (1,)
    c=[0]*(r//2+1)
    for i,v in types[a]:
        d=r-ranks[i];accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    return tuple(c)
@cache
def hg(a):
    r=ranks[a]
    if not r:return (1,)
    c=[0]*((r+1)//2+1)
    for i,v in full(a):
        d=r+1-ranks[i];accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    assert c[0]==0
    return tuple(c[1:])
def measure(g):
    if len(g)<3:return 0
    if len(g)==3:return 4*(g[0]*g[2])/(g[1]**2)
    a=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=np.roots([exp(log(v)-log(g[0])+i*a) for i,v in enumerate(g)][::-1])
    if max(abs(z.imag))>1.e-7:
        p=Poly.from_list(g[::-1],x)
        if p.count_roots(-float('inf'),0)<len(g)-1:return 2
    z=sorted(abs(z))
    return max(4*z[i]*z[i+1]/(z[i]+z[i+1])**2 for i in range(len(z)-1))
for p in (U(3,4),B(6),pg(6,2),pg(6,1009)):
    print(ranks[p],hg(p),measure(hg(p)))
random.seed(325)
def randmat(r,k):
    if r<2:return B(r),('B',r)
    if k==0 or random.random()<.30:
        q=random.choice([2,3,7,23,97,1009,65537])
        if random.randrange(2):return U(r,r+q-1),('U',r,r+q-1)
        return pg(r,q),('P',r,q)
    s=r+random.randrange(min(3,13-r)+1)
    t=random.randrange(1,s)
    a,aa=randmat(t,k-1);b,bb=randmat(s-t,k-1)
    return trunc(prod(a,b),r),('T',r,aa,bb)
best={}
for k in range(1200):
    r=random.randrange(5,12);p,pd=randmat(r,3)
    v=measure(hg(p))
    if r not in best or v>best[r][0]:best[r]=(v,pd)
    if v>=1:print("candidate",pd,hg(p));break
    if len(types)>100000:break
print("trials",k+1,"types",len(types),"best",best)
```
