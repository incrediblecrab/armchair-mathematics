```python
# Search generic projections of PG along a flag of constrained subspaces.
# In block i, the columns of the projection matrix have generic entries
# in its first c_i rows. For a rational W with block-increment vector u,
# the rank is dim(W) - max_i(dim(W intersect E_i)-c_i), including i=0.
# W is a flat iff it contains E_i for the last maximizing i.
import itertools, random, math, numpy as np
from math import comb
from functools import lru_cache

@lru_cache(None)
def gb(n,k,q):
    if not 0<=k<=n:return 0
    return 1 if k==0 or k==n else gb(n-1,k-1,q)+q**k*gb(n-1,k,q)

def calc(B,C,q):
    pts=[]
    for u in itertools.product(*(range(b+1) for b in B)):
        w=list(itertools.accumulate(u)); dif=[0]+[v-c for v,c in zip(w,C)]
        h=max(dif); last=max(i for i,d in enumerate(dif) if d==h)
        if u[:last]==B[:last]:pts.append((sum(u)-h,u))
    pts.sort()
    if len(pts)>380:return None
    F={}
    for t,u in pts:
        D=[0]*(t+2);h=[0]*(t+1)
        if t==0:F[u]=(0,[1]);continue
        for v in itertools.product(*(range(x+1) for x in u)):
            if v not in F:continue
            k,f=F[v]
            A=1;e=0;s=0
            for a,b in zip(u,v):
                A*=gb(a,b,q);e+=b*s;s+=a-b
            d=t-k;w=(-1)**(d+1)*A*q**e
            for j,c in enumerate(f):
                y=w*c; D[j]+=y; D[j+d+1]-=y
                if u==B:h[j+d]-=y
        f=list(itertools.accumulate(D[:-1])); F[u]=t,f
    h=[v+w for v,w in zip(h,f)][:-1]
    assert h==h[::-1]
    g=[];d=len(h)-1
    for j in range(d//2+1):
        g.append(h[j]-sum(g[k]*comb(d-2*k,j-k) for k in range(j)))
    return h,g
def score(g):
    L=list(map(math.log,g));n=len(g)-1;s=(L[0]-L[n])/n
    z=np.roots([math.exp(L[j]-L[0]+s*j) for j in range(n,-1,-1)])
    if max(abs(z.imag)/abs(z))>1.e-7:return -1
    a=sorted(-z.real);return min(math.log(v/u) for u,v in zip(a,a[1:]))
rng=random.Random(3108); best=None; num=0
for it in range(1600):
    m=rng.choice([2,2,3,3,4])
    b=tuple(rng.randint(2,11 if m==2 else 6) for i in range(m))
    c=list(itertools.accumulate(rng.randint(1,x) for x in b))
    if c[-1]<5:continue
    q=rng.choice([2,5,17,101,1009,65537])
    a=calc(b,c,q)
    if a is None:continue
    h,g=a;v=score(g);num+=1
    if best is None or v<best[0]:best=v,b,c,q,g
    if v<0:break
print("Screens:",num,"best:",best[:4])
if best[0]<0:print("Gamma:",best[-1])
```

