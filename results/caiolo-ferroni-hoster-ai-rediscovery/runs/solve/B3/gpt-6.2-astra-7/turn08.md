```python
from math import comb, log, exp
from functools import lru_cache
import random, numpy as np
@lru_cache(None)
def ranklists(r):
    return [tuple(j+1 for j in range(r-1) if m>>j&1) for m in range(1<<(r-1))]
@lru_cache(None)
def indices(r):
    out=[]
    for ranks in ranklists(r+1):
        a=[]
        for k in range(len(ranks)+1):
            # first k avoid the new point; rest contain it
            rr=ranks[:k]+tuple(j-1 for j in ranks[k:])
            mask=sum(1<<(j-1) for j in set(rr) if 0<j<r)
            a.append((ranks[k-1] if k else 0,mask))
        out.append(a)
    return out
def cone(f,r,q):
    pw=[q**j for j in range(r+1)]
    return [sum(pw[i]*f[m] for i,m in a) for a in indices(r)]
def pg(r,q):
    f=[1]
    for j in range(1,r):f=cone(f,j,q)
    return f
def gamm(f,r):
    a=f[:]
    for b in range(r-1):
        k=1<<b
        for m in range(k,len(a)):
            if m&k:a[m]-=a[m-k]
    g=[0]*((r-1)//2+1)
    for m in range(1<<(r-2)):
        if not m&(m<<1):g[m.bit_count()]+=a[~m]
    return g
def score(g):
    if len(g)==3:return (g[1]**2-4*g[0]*g[2])/g[1]**2
    roots=np.roots([exp(log(x)-log(g[0])+i*(log(g[0])-log(g[-1]))/(len(g)-1)) for i,x in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1e-8:return -max(abs(x.imag)/abs(x) for x in roots)
    a=sorted(-x.real for x in roots)
    return min((v-u)/(v+u) for u,v in zip(a,a[1:]))
random.seed(124)
best={}
for trial in range(12000):
    r=1;f=[1];ops=[]
    for s in range(random.randint(6,15)):
        if r>=10 or (r>=3 and random.random()<.19):
            r-=1;ops+=['T'];f=f[:1<<(r-1)]
        else:
            q=random.choice([1,1,2,4,16,256,2**16,2**32])
            f=cone(f,r,q);r+=1;ops.append(q)
    if r<5:continue
    g=gamm(f,r);v=score(g)
    if r not in best or v<best[r][0]:best[r]=(v,ops)
    if v<0:
        print("candidate",r,ops,g,flush=True);break
print(best)
```  

