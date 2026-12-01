```python
from functools import lru_cache
from collections import Counter
from math import comb,log
import numpy as np, random, time
C=lru_cache(None)
def P(r,q=1):return ('p',r,r if q==1 else (q**r-1)//(q-1),q)
def L(n):return ('l',0,n)
def D(a,b):
    if not a[2]:return b
    if not b[2]:return a
    return ('d',a[1]+b[1],a[2]+b[2],*sorted((a,b)))
def T(a,r):return ('t',r,a[2],a) if r<a[1] else a
def E(a,k):
    if not k:return a
    return ('e',a[1]+k,a[2],a,k) if a[1]+k<a[2] else P(a[2])
@C
def gb(n,k,q):
    if k==0 or k==n:return 1
    if q==1:return comb(n,k)
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
@C
def level(m,j):
    t,r,n,*pars=m
    if j>r or j<0:return ()
    if j==r:return ((m,1),)
    if t=='p':
        q,=pars
        return ((P(j,q),gb(r,j,q)),)
    if t=='t':return level(pars[0],j)
    z=Counter()
    if t=='e':
        a,k=pars
        # Every size-j subset is a Boolean flat if its old nullity is < k.
        # The other flats are precisely elongations of old flats of nullity >= k.
        free=comb(n,j)
        for u in range(j-k+1):
            for b,v in level(a,u):
                free-=v*span(b,j)
                if u==j-k and b[2]-u>=k:z[E(b,k)]+=v
        z[P(j)]+=free
        assert free>=0
    else:
        a,b=pars
        for u in range(max(0,j-b[1]),min(j,a[1])+1):
            for f,v in level(a,u):
                for g,w in level(b,j-u):z[D(f,g)]+=v*w
    return tuple((b,v) for b,v in z.items() if v)
@C
def span(m,j):
    r,n=m[1:3]
    if j<r or j>n:return 0
    if j==n:return 1
    return comb(n,j)-sum(v*span(b,j) for u in range(r) for b,v in level(m,u))
@C
def hf(m):
    r=m[1]
    if r==0:return (1,),(1,)
    f=[0]*(r+1);h=f.copy()
    for k in range(r):
        row=[0]*(k+1);s=(-1)**(r-k-1)
        for b,v in level(m,k):
            for i,g in enumerate(hf(b)[1]):row[i]+=v*g
        for i,g in enumerate(row):
            h[i]-=s*g
            for j in range(r-k+1):f[i+j]+=s*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def quality(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(comb(d-2*j,i-j)*z for j,z in enumerate(g)))
    a=np.array([log(x) for x in g]);a-=np.linspace(a[0],a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    return min(abs(z[:-1]/z[1:]-1)),max(abs(z.imag)/abs(z))>1.e-6
start=time.time();best=(100,None);n=0;rng=random.Random(652)
while time.time()-start<100 and n<15000:
    def base():
        q=rng.choice([1,2,7,32,257,65536]);r=rng.randint(2,10)
        return T(P(r+rng.choice([0,2,4]),q),r)
    m=base()
    for i in range(rng.randint(1,4)):
        op=rng.randrange(4)
        if op==0:m=D(m,L(rng.randint(1,6)))
        elif op==1:m=D(m,base())
        elif op==2:m=D(m,P(rng.randint(1,4)))
        m=T(m,rng.randint(4,11))
        m=E(m,rng.randint(1,5))
    m=T(m,rng.randint(5,15))
    if m[1]<5:continue
    h=hf(m)[0];s,b=quality(h);n+=1
    if s<best[0]:best=s,m
    if b:print("candidate",m,h);break
    if n%100==0:level.cache_clear();span.cache_clear();hf.cache_clear()
print(n,best)
```
