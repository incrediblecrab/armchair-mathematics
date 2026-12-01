```python
from math import comb, log
from functools import lru_cache
import random, numpy as np
rng=random.Random(3107)
# Flag f-vector indexed by mask of intermediate ranks.
@lru_cache(None)
def tables(r,nocap):
    n=r+1 if nocap else r
    rows=[]
    for mask in range(1<<(n-1)):
        s=[i for i in range(1,n) if mask>>(i-1)&1]
        for j in range(len(s)+1):
            t=s[:j]+[i-1 for i in s[j:]]
            sub=sum(1<<(i-1) for i in set(t) if 0<i<r)
            rows.append((mask,sub,s[j-1] if j else 0))
    return np.array(rows).T
def cone(a,r,q,up):
    m,s,k=tables(r,up)
    return np.bincount(m,weights=a[s]*np.float_power(q,k))
@lru_cache(None)
def aux(r):
    N=1<<(r-1)
    target=[n for n in range(N//2) if not n&(n<<1)]
    return np.array(target),np.array([n.bit_count() for n in target])
def gamma(a,r):
    a=a.copy()
    for i in range(r-1):
        m=a.reshape(-1,2,1<<i);m[:,1]-=m[:,0]
    target,k=aux(r)
    return np.bincount(k,weights=a[len(a)-1-target])
def unif(r,n):
    A=[1]
    for j in range(1,r):
        b=comb(n,j);A.extend(b*comb(j,0) if m==0 else b*np.prod([comb(v,k) for k,v in zip(s,s[1:]+[j])],dtype=float) for m in range(1<<(j-1)) for s in [[i+1 for i in range(j-1) if m>>i&1]])
    return np.array(A,dtype=float)
@lru_cache(None)
def base(r,n):return unif(r,n)
best={}
for t in range(35000):
    r=rng.randint(2,7); n=rng.choice([r,r+1,100,100003])
    a=base(r,n);m=[('U',r,n)]
    for j in range(rng.randint(3,14)):
        q=rng.choice([1,1,1,2,5,16,101,1024,10007])
        up=r<10 and rng.random()<0.5
        a=cone(a,r,q,up);r+=int(up);m.append(('C' if up else 'TC',q))
        if r>=6 and rng.random()<.14:
            r-=rng.choice([1,2]);a=a[:1<<(r-1)];m.append(('T',r))
    if r<5:continue
    g=gamma(a,r)
    if np.min(g)<=0:continue
    sl=log(g[0]/g[-1])/(len(g)-1)
    roots=sorted(np.roots(np.exp(np.log(g/g[0])+np.arange(len(g))*sl)[::-1]),key=lambda v:v.real)
    s=min(log(abs(x/y)) for x,y in zip(roots,roots[1:]))
    if any(abs(x.imag)>1e-6*abs(x.real) for x in roots):
        print('candidate',t,m,g,roots,flush=True);break
    if r not in best or s<best[r][0]:best[r]=(round(s,6),m,list(np.round(g/g[0],8)))
print(best)
```
