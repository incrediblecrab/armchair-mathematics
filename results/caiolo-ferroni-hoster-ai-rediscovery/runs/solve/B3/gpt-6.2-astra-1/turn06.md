```python
from math import comb,log,exp
from functools import lru_cache as memo
from itertools import product
import numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def U(n,r):
    return [(i,{j:comb(i if i<r else n,j) for j in range(i)}|{i:1}) for i in range(r+1)]
def PG(n,q):
    return [(i,{j:G(i,j,q) for j in range(i+1)}) for i in range(n+1)]
def tr(P,r):
    if r==P[-1][0]:return P
    k=next(i for i,(d,z) in enumerate(P) if d>=r)
    return P[:k]+[(r,{j:v for j,v in P[-1][1].items() if j<k}|{k:1})]
def cone(Q,a,q,r):
    ids=sorted((i+b,i,j) for i in range(a+1) for j,(b,z) in enumerate(Q) if i+b<r)
    ids.append((r,a,len(Q)-1))
    ix={(i,j):s for s,(_,i,j) in enumerate(ids)}
    return [(d,{ix[k,l]:G(i,k,q)*y*q**((i-k)*Q[l][0]) for k in range(i+1) for l,y in Q[j][1].items() if (k,l) in ix}) for d,i,j in ids]
def calc(P):
    deg=P[-1][0]; m=(deg-1)//2; fs=[]
    for i,(d,z) in enumerate(P):
        f=[int(d==0)]+[0]*m
        for j,c in z.items():
            if j==i:continue
            g=d-P[j][0]; s=c if g%2 else -c; old=fs[j]; su=0
            for k in range(m+1):
                su+=old[k]-(old[k-g-1] if k>g else 0)
                f[k]+=s*su
        fs.append(f)
    h=f[:]
    for j,c in P[-1][1].items():
        if j==len(P)-1:continue
        g=deg-P[j][0]
        for k in range(g,m+1):h[k]+=(-1)**g*c*fs[j][k-g]
    gam=[]
    for i,hi in enumerate(h):gam.append(hi-sum(a*comb(deg-1-2*j,i-j) for j,a in enumerate(gam)))
    return gam
def score(g):
    if len(g)==3:return (4*g[0]*g[2]-g[1]**2)/g[1]**2
    v=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*v) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
best={}
import random
rng=random.Random(9746)
for loop in range(26000):
    r=rng.choice([5,5,6,7,8,9,10,11,12])
    a=rng.randrange(1,r)
    b=r-a+rng.choice([0,0,0,1,2])
    u=rng.choice([2,4,8,16,64,256])
    v=u**rng.choice([1,1,2,3])
    w=v**rng.choice([1,1,2,3])
    kind=rng.randrange(3)
    if kind==0 or b<2:
        n=b+rng.randrange(4)
        Q=tr(PG(n,u),b)
        spec=('ptr',n,u,b)
    elif kind==1:
        n=rng.choice([b,b+3,b*b,max(b,u)])
        Q=U(n,b);spec=('U',n,b)
    else:
        f=rng.randrange(1,b); k=b-f+rng.randrange(3)
        Q=cone(PG(k,u),f,v,b);spec=('cone',k,u,f,v,b)
    g=calc(cone(Q,a,w,r))
    s=score(g)
    if r not in best or s>best[r][0]:best[r]=(s,a,w,spec)
    if s>1e-6:
        print('HIT',r,a,w,spec,g, flush=True)
        break
print(best)
```

