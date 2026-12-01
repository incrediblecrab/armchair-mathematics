```python
from math import comb, log, exp
from functools import lru_cache as memo
import random, numpy as np
@memo(None)
def G(n,k,q):
    if k<0 or k>n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@memo(None)
def sub(b,c,B,C,q,Q):
    if C>c or C>B or B>b:return 0
    return G(c,C,q)*sum((-1)**j*q**comb(j,2)*G(c-C,j,q)*G(b-C-j,B-C-j,Q)
                          for j in range(min(c-C,B-C)+1))
def lattice(k,l,q,Q,r):
    ids=sorted((b+i,b,c,i) for b in range(k+1) for c in range(b+1) if sub(k,k,b,c,q,Q)
               for i in range(l+1) if b+i<r)
    ids.append((r,k,k,l))
    return [(d,{t:v for t,(_,B,C,I) in enumerate(ids[:s+1]) if B<=b and C<=c and I<=i
               and (v:=sub(b,c,B,C,q,Q)*G(i,I,q)*q**((c-C)*I))}) for s,(d,b,c,i) in enumerate(ids)]
def calc(P):
    deg=P[-1][0]; m=(deg-1)//2; fs=[]
    for i,(d,z) in enumerate(P):
        f=[int(d==0)]+[0]*m
        for j,c in z.items():
            if j==i:continue
            g=d-P[j][0];s=c if g%2 else -c;old=fs[j];su=0
            for t in range(m+1):
                su+=old[t]-(old[t-g-1] if t>g else 0)
                f[t]+=s*su
        fs.append(f)
    h=f[:]
    for j,c in P[-1][1].items():
        if j==len(P)-1:continue
        g=deg-P[j][0]
        for t in range(g,m+1):h[t]+=(-1)**g*c*fs[j][t-g]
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
rng=random.Random(741)
for it in range(5000):
    r=rng.choice([5,6,7,8,9,10,11,12])
    n=r+rng.choice([0,0,0,1,2,3]);k=rng.randrange(2,n)
    q=rng.choice([2,4,8,32,256,1024]);Q=q**rng.choice([2,3,4,6,8])
    g=calc(lattice(k,n-k,q,Q,r));s=score(g)
    if r not in best or s>best[r][0]:best[r]=(s,n,k,q,Q)
    if s>1e-6:
        print("hit",r,n,k,q,Q,g);break
print(best)
```
