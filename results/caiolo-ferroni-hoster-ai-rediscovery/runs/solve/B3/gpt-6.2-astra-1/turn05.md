```python
from math import comb, log, exp
from functools import lru_cache as memo
import numpy as np
@memo(None)
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
# Sparse subflat counts, [rank, dict(type -> count)], top type last.
def U(n,r):
    return [(i,{j:comb(i if i<r else n,j) for j in range(i)}|{i:1}) for i in range(r+1)]
def PG(n,q):
    return [(i,{j:G(i,j,q) for j in range(i+1)}) for i in range(n+1)]
def combine(P,Q,r,cone=1):
    # cone >1: P must be PG over GF(cone), Q representable over that field.
    ids=sorted((P[i][0]+Q[j][0],i,j) for i in range(len(P)) for j in range(len(Q)) if P[i][0]+Q[j][0]<r)
    ids.append((r,len(P)-1,len(Q)-1))
    ix={(i,j):s for s,(_,i,j) in enumerate(ids)}
    return [(d,{ix[k,l]:x*y*cone**((P[i][0]-P[k][0])*Q[l][0]) for k,x in P[i][1].items() for l,y in Q[j][1].items() if (k,l) in ix}) for d,i,j in ids]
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
    v=(log(g[0])-log(g[-1]))/(len(g)-1)
    roots=np.roots([exp(log(a)-log(g[0])+i*v) for i,a in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots):return max(abs(x.imag/x) for x in roots)
    roots=sorted(roots.real)
    return -min(1-y/x for x,y in zip(roots,roots[1:]))
best={}
import random
rng=random.Random(342)
for loop in range(4000):
    q=rng.choice([2,5,29,1009,100003])
    r=rng.randint(5,14)
    def gen(n,depth=0):
        op=rng.randrange(5) if n>=2 and depth<=2 else 0
        if op==0:
            s=rng.choice([1,1,1,2,3])
            if s==1:return PG(n,q),('p',n)
            t=rng.choice([n,max(n,min(q,n*3)),max(n,q)])
            return U(t,n),('u',t,n)
        a=rng.randint(1,n-1);b=n-a
        if op in (3,4):b+=rng.randint(0,min(4,a))
        P,sp=(PG(a,q),('p',a)) if op in (2,4) else gen(a,depth+1)
        Q,sq=gen(b,depth+1)
        return combine(P,Q,n,q if op in (2,4) else 1),(op,n,sp,sq)
    P,s=gen(r)
    g=calc(P);v=score(g)
    if r not in best or v>best[r][0]:best[r]=(v,q,s)
    if v>=0:
        print("candidate",r,q,s,g,flush=True)
        if v>1e-5:break
print(best)
```
