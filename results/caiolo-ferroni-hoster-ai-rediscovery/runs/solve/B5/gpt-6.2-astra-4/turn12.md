```python
from math import comb,log,lcm
from functools import lru_cache as lc
import time,random,numpy as np
C=lc(None)
@C
def gb(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def hist(d,j,s,Q,c):
    # Number of c-dimensional Q-spaces meeting the distinguished
    # subgeometry PG(j-1,s) in each possible rank, by binomial inversion.
    a=[gb(j,i,s)*gb(d-i,c-i,Q) for i in range(min(c,j)+1)]
    for h in reversed(range(len(a))):
        for i in range(h):a[i]-=gb(h,i,s)*a[h]
    assert min(a)>=0
    return tuple(a)
@C
def pg(n,q):
    if n==0:return (1,)
    f=[0]*(n+1)
    for k in range(n):
        v=(-1)**(n-k-1)*gb(n,k,q)
        for i,g in enumerate(pg(k,q)):
            for h in range(n-k+1):f[i+h]+=v*g
    return tuple(f)
@C
def hf(d,j,s,Q,n,t,r):
    # In a Q-space D+V, keep a subgeometry of rank j inside D, and
    # every point projecting onto the chosen subgeometry PG(n-1,t) in V.
    # Return the two polynomials after truncation to rank r.
    if r==0:return (1,),(1,)
    rows=[[0]*(k+1) for k in range(r)]
    for k in range(min(r,j+1)):
        for i,g in enumerate(pg(k,s)):rows[k][i]+=g*gb(j,k,s)
    for c in range(min(d,r-2)+1):
        for k in range(1,min(n,r-c-1)+1):
            v=gb(n,k,t)*Q**((d-c)*k)
            for i,z in enumerate(hist(d,j,s,Q,c)):
                if z:
                    for h,g in enumerate(hf(c,i,s,Q,k,t,k+c)[1]):rows[k+c][h]+=g*v*z
    f=[0]*(r+1);h=f.copy()
    for k,row in enumerate(rows):
        sign=(-1)**(r-k-1)
        for i,g in enumerate(row):
            h[i]-=sign*g
            for z in range(r-k+1):f[i+z]+=sign*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def quality(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(comb(d-2*j,i-j)*z for j,z in enumerate(g)))
    a=np.array([log(x) for x in g]);a-=np.linspace(a[0],a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    return min(abs(z[:-1]/z[1:]-1)),max(abs(z.imag)/abs(z))>1.e-6,g
start=time.time();best=(100,None);ncase=0;rng=random.Random(3540)
while time.time()-start<90 and ncase<20000:
    d=rng.randint(1,8);n=rng.randint(1,8)
    if n+d<5:continue
    j=rng.randint(0,d);a=rng.choice([0,1,2,3,4,6,8]);b=rng.choice([0,1,2,3,4,6,8])
    e=lcm(a or 1,b or 1)*rng.choice([1,1,2,3,5])
    m=(d,j,2**a,2**e,n,2**b,rng.randint(5,n+d))
    h=hf(*m)[0];s,b,g=quality(h);ncase+=1
    if s<best[0]:best=s,m
    if b:print("candidate",m,h,g);break
    if ncase%250==0:hf.cache_clear();hist.cache_clear()
print(ncase,best)
```
