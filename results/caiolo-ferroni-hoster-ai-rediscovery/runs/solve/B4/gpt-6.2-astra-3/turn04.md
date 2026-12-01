```python
from math import comb, gcd
from functools import cache
from collections import Counter
import itertools, random, time
start=time.monotonic()
rows=[{}]; R=[0]; ids={():0}
def node(c):
    k=tuple(sorted((i,m) for i,m in c.items() if m))
    if k not in ids:
        ids[k]=len(rows); rows.append(dict(k)); R.append(1+max(R[i] for i,m in k))
    return ids[k]
@cache
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@cache
def pg(r,q):
    return node({pg(j,q):ga(r,j,q) for j in range(r)}) if r else 0
@cache
def u(r,n):
    return node({pg(j,1):comb(n,j) for j in range(r)}) if r else 0
def full(a):return (*rows[a].items(),(a,1))
@cache
def prod(a,b):
    if a>b:return prod(b,a)
    if a==0:return b
    c=Counter()
    for i,m in full(a):
        for j,n in full(b):
            if (i,j)!=(a,b):c[prod(i,j)]+=m*n
    return node(c)
@cache
def trunc(a,r):
    return a if r==R[a] else node({j:m for j,m in rows[a].items() if R[j]<r})
@cache
def cone(a,q):
    c=Counter()
    for j,m in full(a):
        c[j]+=m*q**R[j]
        if j!=a:c[cone(j,q)]+=m
    return node(c)
@cache
def bas(d):
    return [(-1)**i*comb(d-i,i) for i in range(d//2+1)]
@cache
def gam(a,e=1):
    if a==0:return (1,)
    p=[0]*((R[a]-e)//2+1)
    for j,m in rows[a].items():
        d=R[a]-R[j]; m*=(-1)**(d-1)
        for i,b in enumerate(bas(d-e)):
            for h,v in enumerate(gam(j,0)):p[i+h]+=m*b*v
    return tuple(p)
def prim(p):
    while p and not p[-1]:p.pop()
    return [v//gcd(*p) for v in p] if p else []
def bad(p):
    p=prim(list(p))
    q=prim([i*v for i,v in enumerate(p) if i])
    sig=[]
    while q:
        sig.append((len(p),p[-1]))
        while len(p)>=len(q):
            a=p[-1]; b=q[-1]; g=gcd(a,b)
            a=a//g*(1 if b>0 else -1); b=abs(b)//g
            p=prim([b*u-a*v for u,v in zip(p,[0]*(len(p)-len(q))+q)])
        p,q=q,[-v for v in p]
    sig.append((len(p),p[-1]))
    def var(s):return sum(u*v<0 for u,v in zip(s,s[1:]))
    return var([(-1)**(n-1)*v for n,v in sig])-var([v for n,v in sig])!=sig[0][0]-sig[-1][0]
assert bad((4,19,23)) and gam(u(3,4))==(3,5)
tested=set()
def check(a,desc):
    if a in tested:return
    tested.add(a)
    g=gam(a)
    if bad(g):
        print("FOUND",desc,R[a],g,flush=True)
        raise SystemExit
for r in (5,7,9):
    for q in (2,16,256):
        a=pg(r,q)
        for s in (2,3,4,r):
            for n in (s,2*s,q+s,q*q+s):
                for b,bdesc in ((u(s,n),('U',s,n)),(pg(s,q),('PG',s,q))):
                    z=prod(a,b)
                    for t in range(r-2,min(12,R[z])+1):
                        check(trunc(z,t),('trunc-prod',r,q,bdesc,t))
    print("prod rank",r,len(tested),round(time.monotonic()-start,1),flush=True)
random.seed(123)
for it in range(2500):
    r=random.choice([3,4,5,6,7])
    a=u(r,random.choice([r,r+1,2*r,16,50,256])); desc=[("U",R[a],rows[a].get(1))]
    field=256
    for _ in range(random.randint(2,7)):
        k=random.randrange(4)
        if k==0 and R[a]<12:
            a=cone(a,field);desc.append(('cone',field))
        elif k==1 and R[a]>=5:
            t=random.randint(max(3,R[a]-3),R[a]-1)
            a=trunc(a,t);desc.append(('trunc',t))
        else:
            s=random.randint(1,4); n=random.choice([s,s+1,2*s,32,256])
            b=u(s,n); t=random.randint(max(3,R[a]-1),min(12,R[a]+s))
            a=trunc(prod(a,b),t);desc.append(('prod-trunc',s,n,t))
        if R[a]>=5:check(a,desc)
    if time.monotonic()-start>160:break
print("tested",len(tested),"nodes",len(rows),"secs",round(time.monotonic()-start,1))
```
