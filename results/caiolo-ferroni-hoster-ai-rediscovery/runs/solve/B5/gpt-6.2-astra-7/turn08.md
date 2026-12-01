```python
from math import comb
from itertools import combinations
from functools import lru_cache
import random,time
import numpy as np

# Parallel-connect arbitrary long lines to specified points of a simple
# rank-3 matroid. Its planes (base lines) form a pairwise balanced design.
# Flat types (X,I): X is the base flat and I the set of occupied new lines.
# For i in I there are m_i choices over X if its root is outside X, else 1.
# In [ (X,I),(Y,J) ] the absolute Mobius invariant is |mu(X,Y)|
# times the product of m_i for i in J\I whose root belongs to Y\X
# (modular base flat, or successive rank-one modular extensions).
def plane(n,lines):
    lines=set(lines)
    for a,b in combinations(range(n),2):
        p=(1<<a)|(1<<b)
        if not any(p&L==p for L in lines): lines.add(p)
    return [0]+[1<<a for a in range(n)]+list(lines)+[(1<<n)-1]

def calc(n,L,roots,m):
    t=len(m); r=t+3; R=(1<<t)-1
    # Carry-free evaluation of exact polynomial sums
    N=n+sum(m)
    B=1 << (r*(N.bit_length()+r.bit_length()+3))
    W=[0]+[(B**j-B)//(B-1) for j in range(1,r+1)]
    prod=[1]
    for a in m: prod += [v*a for v in prod]
    def rk(X):
        return 0 if not X else 1 if X.bit_count()==1 else 3 if X==(1<<n)-1 else 2
    table=[]
    for y,Y in enumerate(L):
        cov=[]; mu={}
        for x,X in reversed(list(enumerate(L[:y+1]))):
            if X&Y!=X: continue
            mu[X]=1 if X==Y else -sum(v for z,v in mu.items() if z&X==X)
            d=rk(Y)-rk(X)
            D=sum((1<<i) for i,p in enumerate(roots) if ((Y^X)>>p)&1)
            if X!=Y: cov.append((x,d,D,abs(mu[X])))
        DY=sum(1<<i for i,p in enumerate(roots) if Y>>p&1)
        vals=[]
        for j in range(1<<t):
            if y==len(L)-1 and j!=R:
                pass # lower subsets here are needed even in the final row
            v=abs(mu[0])*prod[j&DY]
            u=j
            while u:
                u=(u-1)&j
                v+=vals[u]*W[(j^u).bit_count()]
            for x,d,D,mob in cov:
                w=mob*prod[j&D]; u=j
                while True:
                    v+=table[x][u]*w*W[d+(j^u).bit_count()]
                    if not u: break
                    u=(u-1)&j
            vals.append(v)
        table.append(vals)
    a=table[-1][-1]; h=[]
    for i in range(r):
        a,b=divmod(a,B); h.append(b)
    assert a==0 and h==h[::-1]
    g=[]
    for i in range((r-1)//2+1):
        a=h[i]; g.append(a)
        for j in range(r-2*i): h[i+j]-=a*comb(r-1-2*i,j)
    return g

rng=random.Random(31008); start=time.monotonic(); best=(2,None); count=0
while time.monotonic()-start<70 and count<4500:
    n=rng.randrange(4,11)
    lines=set()
    for _ in range(rng.randrange(10)):
        l=sum(1<<a for a in rng.sample(range(n),rng.randint(3,n-1)))
        if all((l&k).bit_count()<2 for k in lines): lines.add(l)
    L=plane(n,lines)
    t=rng.randint(2,7)
    roots=rng.choices(range(n),k=t)
    m=rng.choices([1,2,3,7,128,10000,10**10],k=t)
    g=calc(n,L,roots,m); count+=1
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=[a/g[0]*scale**i for i,a in enumerate(g)]
    z=np.sort(np.roots(w[::-1]))
    s=-1 if max(abs(z.imag))>1.e-7 else min(np.diff(z.real)/-z.real[:-1])
    if s<best[0]: best=s,(n,lines,roots,m,g)
    if s<0: break
print("Rank-three base with parallel-connected lines:",count,"closest",best)
```

