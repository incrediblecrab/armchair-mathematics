```python
from math import comb,log,exp
from functools import lru_cache as memo
import random,numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
def base(n,r,q,af=False):
    return [(i,{j:(comb(i if i<r else n,j) if q==1 else
        (1 if af and j==0 else G((i if i<r else n)-int(af),j-int(af),q)* (q**((i if i<r else n)-j) if af else 1))) for j in range(i)}|{i:1}) for i in range(r+1)]
def cone(Q,a,c,q,r):
    ids=sorted((k+l+b,k,l,j) for k in range(c+1) for l in range(a-c+1) for j,(b,z) in enumerate(Q)
               if (j or not l) and k+l+b<r)
    ids.append((r,c,a-c,len(Q)-1))
    ix={(k,l,j):s for s,(_,k,l,j) in enumerate(ids)}
    P=[]
    for d,k,l,j in ids:
        z={}
        for K in range(k+1):
            for L in range(l+1):
                mul=G(k,K,q)*G(l,L,q)*q**((k-K)*L)
                for J,y in Q[j][1].items():
                    if (K,L,J) in ix:z[ix[K,L,J]]=mul*y*q**((k+l-K-L)*Q[J][0])
        P.append((d,z))
    return P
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
rng=random.Random(96893)
for it in range(22000):
    r=rng.choice([5,5,5,6,7,8,9,10,11,12])
    a=rng.randrange(1,r); b=r-a+rng.choice([0,0,0,1,2]);c=rng.randrange(a+1)
    u=2**rng.choice([1,2,4,8]);q=u**rng.choice([1,1,2,3])
    v=q**rng.choice([1,1,2])
    if rng.random()<.54 and b>=2:
        f=rng.randrange(1,b); k=b-f+rng.randrange(3)
        cc=rng.randrange(f+1);af=rng.randrange(2)
        Q=cone(base(k,k,u,af),f,cc,q,b);spec=('cone',k,u,af,f,cc,q,b)
    else:
        n=b+rng.randrange(6);af=rng.randrange(2);field=rng.choice([1,u,u])
        Q=base(n,b,field,af);spec=('base',n,b,field,af)
    g=calc(cone(Q,a,c,v,r))
    s=score(g)
    if r not in best or s>best[r][0]:best[r]=(s,a,c,v,spec)
    if s>1e-6:
        print('HIT',r,a,c,v,spec,g, flush=True)
        break
print(best)
```

