```python
import numpy as np, random, time
from functools import lru_cache
from math import comb
random.seed(47)
@lru_cache(None)
def C(r):
    d=[[[],[]] for i in range(r+1)]
    for s in range(1<<r):
        a=[i+1 for i in range(r) if s>>i&1]
        for k in range(len(a)+1):
            t=sum(1<<(j-1) for j in set(a[:k]+[j-1 for j in a[k:]]) if 0<j<r)
            e=a[k-1] if k else 0
            d[e][0].append(s);d[e][1].append(t)
    return [(np.array(x),np.array(y)) for x,y in d]
def cone(f,r,q):
    out=np.zeros(1<<r,dtype=object)
    for e,(s,t) in enumerate(C(r)): out[s]+=f[t]*q**e
    return out
@lru_cache(None)
def indices(r):
    a=1<<(r-1)
    return [np.array([a-1-s for s in range(a//2) if not s&(s>>1) and s.bit_count()==k]) for k in range((r-1)//2+1)]
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i));m[:,1,:]-=m[:,0,:]
    return [sum(h[s]) for s in indices(r)]
def score(g):
    if len(g)==3: return g[1]**2/(4*g[0]*g[2])-1
    # scale variable via logs if coefficients are very large
    from math import log,exp
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    z=sorted(np.roots([exp(log(a)-log(g[0])+scale*i) for i,a in enumerate(g)][::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>1e-8*abs(x) for x in z): return -max(abs(x.imag) for x in z)
    return min(abs(x/y-1) for x,y in zip(z,z[1:]))
best={}
start=time.monotonic()
for n in range(6000):
    r=random.randrange(2,7); npoints=random.choice([r,r+5,200,1000000])
    f=np.array([1]* (1<<(r-1)),dtype=object)
    for s in range(1,len(f)):
        j=s.bit_length();t=s^(1<<(j-1));i=t.bit_length()
        f[s]=f[t]*comb(npoints-i,j-i)
    ops=[('U',r,npoints)]
    for _ in range(random.randint(4,11)):
        q=random.choice([1,1,1,2,2,8,2**10,2**20])
        f=cone(f,r,q);r+=1;ops.append(q)
        if r>=5 and (r>=11 or random.random()<.30):
            r-=random.randint(1,min(3,r-3))
            f=f[:1<<(r-1)];ops.append(('trunc',r))
        if r>=5:
            g=gamma(f,r);sc=score(g)
            if r not in best or sc<best[r][0]: best[r]=(sc,ops[:],g)
            if sc<0:
                print("candidate (field compatibility must be checked)",r,ops,g,flush=True)
                raise SystemExit
    if time.monotonic()-start>235: break
for r,(sc,ops,g) in sorted(best.items()): print(r,sc,ops)
```

