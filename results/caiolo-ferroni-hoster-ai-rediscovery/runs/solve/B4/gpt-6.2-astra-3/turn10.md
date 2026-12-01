```python
from math import comb
from functools import cache
from collections import Counter
import itertools, numpy as np, random, time
start=time.monotonic()
rows=[{}]; R=[0]; npts=[0]; ids={():0}
def add(c):
    k=tuple(sorted((i,m) for i,m in c.items() if m))
    if k not in ids:
        i=len(rows);ids[k]=i;rows.append(dict(k));R.append(1+max(R[j] for j,m in k));npts.append(1 if R[i]==1 else sum(m for j,m in k if R[j]==1))
    return ids[k]
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def pg(r,q):
    return add({pg(j,q):G(r,j,q) for j in range(r)}) if r else 0
@cache
def u(r,n):
    return add({pg(j,1):comb(n,j) for j in range(r)}) if r else 0
def full(a):return (*rows[a].items(),(a,1))
@cache
def mul(a,b):
    if a>b:return mul(b,a)
    if a==0:return b
    c=Counter()
    for i,m in full(a):
        for j,n in full(b):
            if (i,j)!=(a,b):c[mul(i,j)]+=m*n
    return add(c)
@cache
def subsets(a,k):
    if k>npts[a] or k<R[a]:return 0
    return comb(npts[a],k)-sum(m*subsets(j,k) for j,m in rows[a].items())
@cache
def freq(a,k,nullbound):
    return sum(m*subsets(j,k) for j,m in full(a) if k-R[j]<nullbound)
@cache
def free(a,b):
    if not a:return b
    if not b:return a
    c=Counter()
    for i,m in rows[a].items():
        l=R[a]-R[i]
        for k in range(min(npts[b]+1,R[b]+l)):
            t=freq(b,k,l)
            if t:c[mul(i,pg(k,1))]+=m*t
    for j,m in rows[b].items():c[free(a,j)]+=m
    return add(c)
@cache
def path(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def gam(a,e):
    if not a:return (1,)
    p=[0]*((R[a]-e)//2+1)
    for j,m in rows[a].items():
        d=R[a]-R[j];m*=(-1)**(d-1)
        for i,b in enumerate(path(d-e)):
            for h,v in enumerate(gam(j,0)):p[i+h]+=m*b*v
    return tuple(p)
tested=set()
def check(a,desc):
    if a in tested or R[a]<5:return
    tested.add(a);p=gam(a,1)
    z=np.roots([c/p[0] for c in p[::-1]])
    if min(p)<=0 or max(abs(z.imag))>1.e-6:
        print("candidate",desc,p,z,flush=True)
        raise SystemExit
rng=random.Random(43485)
def seed(maxr):
    r=rng.randint(2,maxr)
    if rng.randrange(2):
        n=rng.choice([r,r+1,2*r,30,300,10000]);return u(r,n),('U',r,n)
    q=rng.choice([2,4,16,128,4096]);return pg(r,q),('PG',r,q)
for it in range(12000):
    a,d=seed(9)
    for h in range(rng.randint(1,4)):
        b,f=seed(min(8,19-R[a]))
        k=rng.randrange(5)
        if k<2:a,d=free(a,b),('free',d,f)
        elif k<4:a,d=free(b,a),('free',f,d)
        else:a,d=mul(a,b),('sum',d,f)
        check(a,d)
        if rng.randrange(3)==0 and R[a]>5:
            r=rng.randint(5,R[a]-1);a,d=add({j:m for j,m in rows[a].items() if R[j]<r}),('trunc',r,d)
            check(a,d)
        if R[a]>=17:break
    if time.monotonic()-start>175 or len(rows)>110000:break
print("distinct checked",len(tested),"nodes",len(rows),"secs",round(time.monotonic()-start,1))
```
