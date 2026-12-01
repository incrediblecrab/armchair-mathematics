```python
from functools import cache
from collections import Counter
from math import comb,log
import numpy as np, random
D=[()]; R=[0]; ids={():0}
def add(c):
    k=tuple(sorted((i,m) for i,m in c.items() if m))
    if k not in ids:
        ids[k]=len(D);D.append(k);R.append(1+max(R[i] for i,m in k))
    return ids[k]
@cache
def qb(n,k,q):
    return 1 if k==0 or k==n else qb(n-1,k-1,q)+q**k*qb(n-1,k,q)
@cache
def pg(r,q):
    return add({pg(j,q):qb(r,j,q) for j in range(r)})
@cache
def ag(r,q):
    return add({ag(j,q):q**(r-j)*qb(r-1,j-1,q) if j else 1 for j in range(r)})
@cache
def u(r,n):
    return add({pg(j,1):comb(n,j) for j in range(r)})
@cache
def tr(i,k):
    return i if R[i]==k else add({j:m for j,m in D[i] if R[j]<k})
@cache
def prod(i,j):
    if i>j:return prod(j,i)
    if not i:return j
    c=Counter()
    for a,n in D[i]+((i,1),):
        for b,m in D[j]+((j,1),):
            if (a,b)!=(i,j):c[prod(a,b)]+=n*m
    return add(c)
@cache
def fh(i):
    if not i:return (1,),(1,)
    r=R[i]; f=[0]*(r+1); h=[0]*(r+1)
    for j,m in D[i]:
        d=r-R[j]; s=(-1)**(d+1)*m
        for k,v in enumerate(fh(j)[0]):
            v*=s
            for t in range(k,k+d+1):f[t]+=v
            h[k+d]-=v
    h=[a+b for a,b in zip(h,f)]
    assert h[-1]==0 and h[:-1]==h[-2::-1]
    return tuple(f),tuple(h[:-1])
def gamma(h):
    d=len(h)-1;g=[]
    for k in range(d//2+1):
        g.append(h[k]-sum(c*comb(d-2*j,k-j) for j,c in enumerate(g)))
    return g
def qual(g):
    if len(g)<3:return 1.
    z=[log(v) for v in g]; a=(z[0]-z[-1])/(len(g)-1)
    z=[v-z[0]+k*a for k,v in enumerate(z)]
    roots=np.roots(np.exp(np.array(z[::-1])-max(z)))
    if any(v.imag!=0 or v.real>=0 for v in roots):return 0.
    rs=sorted(-roots.real)
    return min((b-a)/(a+b) for a,b in zip(rs,rs[1:]))
print('U34:',fh(u(3,4))[1])
for r in [5,7,9,12]:
    print('rank',r,[(q,round(qual(gamma(fh(pg(r,q))[1])),4), round(qual(gamma(fh(ag(r,q))[1])),4) if q>1 else None) for q in [1,2,7,101,10009]])
pool={}; best={}
def record(i,s):
    if i not in pool:
        pool[i]=s
        if R[i]>=5:
            v=qual(gamma(fh(i)[1]))
            if v<best.get(R[i],(2,))[0]:best[R[i]]=(v,s)
            if not v: print('candidate',s,gamma(fh(i)[1]),flush=True);raise SystemExit
    return i
for r in range(1,14):
    for q in [1,2,7,101]:
        record(pg(r,q),f'PG{r},{q}')
        if q>1:record(ag(r,q),f'AG{r},{q}')
    for n in [r,r+1,2*r,1000,10**7]:record(u(r,n),f'U{r},{n}')
rng=random.Random(44)
for t in range(5000):
    i,j=rng.choices(list(pool),k=2); m=R[i]+R[j]
    if m>14:continue
    k=rng.randrange(2,m+1)
    record(tr(prod(i,j),k),f't{k}({pool[i]}+{pool[j]})')
print('tested',len(pool))
for k,v in sorted(best.items()):print(k,round(v[0],5),v[1])
```
