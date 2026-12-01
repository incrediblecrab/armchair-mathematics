```python
from functools import lru_cache as lc
from math import comb, factorial, log, exp
import numpy as np, random, time
C=lc(None)
@C
def gb(n,k,q):
    if not k or k==n:return 1
    if q==1:return comb(n,k)
    return gb(n-1,k-1,q)+q**k*gb(n-1,k,q)
def pts(n,q):return n if q==1 else (q**n-1)//(q-1)
def reg(n,q,b):return ('p',n,q,b) # direct sum of PG(n-1,q) and b coloops
def lift(n,q,a,t,delp):return ('s',n,q,a,t,delp)
def rank(m):return m[1]+(m[3] if m[0]=='p' else 1)
@C
def rows(m):
    n,q=m[1:3]
    if m[0]=='p':
        b=m[3]
        return tuple((reg(k,q,j),gb(n,k,q)*comb(b,j)) for k in range(n+1) for j in range(b+1))
    a,t,delp=m[3:]
    # Start with a structured cone, whose sections over a k-flat number a^k;
    # then insert t generic extra points on every line through the apex.
    # An apex-avoiding flat has a structured part and j generic lifts whose
    # projected points are independent modulo that part.
    out=[]
    for k in range(n+1):
        if (k or not delp):
            out.append((lift(k,q,a,t,delp),gb(n,k,q)))
        f=gb(n,k,q)*a**k
        for j in range(n-k+1):
            if f:out.append((reg(k,q,j),f//factorial(j)))
            f*=t*(pts(n,q)-pts(k+j,q))
    return tuple(out)
@C
def pol(m,r):
    if r==0:return (1,),(1,)
    f=[0]*(r+1);h=f.copy()
    for b,v in rows(m):
        k=rank(b)
        if k>=r:continue
        s=(-1)**(r-k-1)*v
        for i,g in enumerate(pol(b,k)[1]):
            h[i]-=s*g
            for j in range(r-k+1): f[i+j]+=s*g
    h=[a+b for a,b in zip(h,f)]
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),tuple(f)
def quality(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(g)))
    if min(g)<=0:return 0,True,g
    a=np.array([log(x) for x in g]);a-=np.linspace(a[0],a[-1],len(a))
    z=np.sort(np.roots(np.exp(a[::-1])))
    return min(abs(z[:-1]/z[1:]-1)),max(abs(z.imag)/abs(z))>1.e-6,g
start=time.time();best=(100,None);ncase=0
rng=random.Random(30143)
while time.time()-start<70 and ncase<18000:
    n=rng.randrange(4,16);q=rng.choice([1,2,3,7,32,257,4096])
    a=rng.choice([0,1,q,max(q,2)**2,max(q,2)**4])
    t=rng.choice([1,2,7,max(q,2)**rng.randint(1,6),rng.randint(1,10000)])
    if a+t<2:t=2
    m=lift(n,q,a,t,rng.randrange(2));r=rng.randint(5,n+1)
    h=pol(m,r)[0]
    s,b,g=quality(h);ncase+=1
    if s<best[0]:best=s,(m,r)
    if b:print("candidate",m,r,h,g);break
    if ncase%500==0:pol.cache_clear();rows.cache_clear()
print(ncase,best)
```
