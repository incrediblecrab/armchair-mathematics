```python
from math import comb
from functools import lru_cache

@lru_cache(None)
def gb(n,k,q):
    if not 0<=k<=n:return 0
    z=1
    for i in range(1,min(k,n-k)+1):z=z*(q**(n+1-i)-1)//(q**i-1)
    return z

@lru_cache(None)
def mob(a,b,q,r):
    if r==a+b:return q**comb(a,2)
    return sum((-1)**(r+i+j+1)*gb(a,i,q)*comb(b,j)*q**comb(i,2) for i in range(min(r-1,a)+1) for j in range(min(b,r-1-i)+1))

@lru_cache(None)
def hh(a,b,q,r):
    if r==0:return (1,)
    h=[mob(a,b,q,r)]+[0]*(r-1)
    for i in range(min(a,r-2)+1):
        for j in range(min(b,r-2-i)+1):
            d=r-i-j
            w=gb(a,i,q)*comb(b,j)*mob(a-i,b-j,q,d)
            for k,v in enumerate(hh(i,j,q,i+j)):
                for l in range(1,d):h[l+k]+=v*w
    return tuple(h)

def gam(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g

for r in (5,6,7,8):
    s=r-1
    for q in (2,3,5,7,11,17,31,64,101,251,1024,65536):
        h=[u-q**(s*s)*v for u,v in zip(hh(2*s,q**s,q,r),hh(s,1,q,r))]
        g=gam(h)
        ratio=g[1]**2/(g[2]*g[0])
        print(r,q,ratio,flush=True)
        if ratio<2 or (len(g)==3 and ratio<4):
            print('FOUND',h,g,flush=True);break
```

