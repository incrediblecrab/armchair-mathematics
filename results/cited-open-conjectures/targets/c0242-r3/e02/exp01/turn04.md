```python
from math import comb, isqrt
from collections import Counter
from functools import lru_cache
from time import monotonic
import numpy as np

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]
P = [p for p in range(3,max(ns)+1,2)
     if all(p%d for d in range(3,isqrt(p)+1,2))]

@lru_cache(maxsize=2048)
def lucas(n,p):
    z=[(0,1)]
    place=1
    while n:
        n,d=divmod(n,p)
        ws=[comb(d,i)*(-1)**i % p for i in range(d+1)]
        z=[(k+i*place,w*b%p) for k,w in z for i,b in enumerate(ws)]
        place*=p
    return z

@lru_cache(maxsize=2048)
def equalities(p,W):
    if len(W)<2 or len(W)>=p+1: return ()
    mask=(1<<p)-1
    def add(s,w): return s | ((s<<w)&mask) | (s>>(p-w))
    s,blocks=1,0
    for w in W:
        s=add(s,w)
        if s==mask:
            blocks+=1
            if blocks==3: return ()
            s=1
    memo,out={},[]
    for i,a in enumerate(W):
        for j in range(i+1,len(W)):
            key=tuple(sorted((a,W[j])))
            if key not in memo:
                s=1
                for l,w in enumerate(W):
                    if l!=i and l!=j:
                        s=add(s,w)
                        if (s>>(-a%p))&1: break
                memo[key]=not ((s>>(-a%p))&1)
            if memo[key]: out.append((i,j))
    return tuple(out)

def classes(n):
    rows=[(p,n//p,n%p) for p in P if p<=n and n%p<=3]
    par=list(range(n+1))
    def root(k):
        while par[k]!=k:
            par[k]=par[par[k]]
            k=par[k]
        return k
    while True:
        changed=False
        for p,r,h in rows:
            for u in range(h+1):
                c=Counter()
                for b,w in lucas(r,p): c[root(p*b+u)]+=w
                items=[(v,w%p) for v,w in c.items() if w%p]
                for i,j in equalities(p,tuple(w for v,w in items)):
                    a,b=root(items[i][0]),root(items[j][0])
                    if a!=b:
                        par[max(a,b)]=min(a,b)
                        changed=True
        if not changed: break
    return [root(k) for k in range(n+1)]

U=np.uint64
G=U(0x8000800080008000)
L=0x0001000100010001
def halves(items,p,sign):
    bias=G-U(L*p)
    a=np.zeros(1,dtype=np.uint64)
    first=np.full(1,32767,dtype=np.int16)
    for d,c in items:
        v=U(sum((sign*w%p)<<(16*j) for j,w in enumerate(c)))
        z=a+v
        z-=(((z+bias)&G)>>U(15))*U(p)
        first=np.concatenate((first,np.full(len(a),d,dtype=np.int16)))
        a=np.concatenate((a,z))
    return a,first

def possible(items,p):
    items=sorted(items,reverse=True)
    t=len(items)//2
    a,da=halves(items[:t],p,1)
    b,db=halves(items[t:],p,-1)
    out=set()
    for x,dx,y,dy in [(a,da,b,db),(b,db,a,da)]:
        # Among equal signatures choose the smallest mask, hence the mate
        # whose first occupied radius is latest. Test both orientations.
        order=np.argsort(y,kind='stable')
        key=np.append(y[order],U(2**64-1))
        ix=np.searchsorted(key,x)
        ok=np.flatnonzero(key[ix]==x)
        out.update(map(int,np.unique(np.minimum(dx[ok],dy[order[ix[ok]]]))))
    out.discard(32767)
    return out

# Check the entire join, including collisions, zero columns and empty halves.
from itertools import product
for p,m in [(3,9),(5,8),(8191,7),(8191,0)]:
    items=[(i//2,tuple(((i%4)*j+i%3)%p for j in range(4))) for i in range(m)]
    brute={min(d for (d,c),v in zip(items,bits) if v)
           for bits in product(range(2),repeat=m)
           if any(bits) and all(sum(v*c[j] for (d,c),v in zip(items,bits))%p==0
                                for j in range(4))}
    assert possible(items,p)==brute

def run(n,cap=30):
    roots=classes(n)
    center=n//2
    rad={}
    for k,v in enumerate(roots):
        rad[v]=min(rad.get(v,n),k,n-k)
    unresolved=set(range(center+1))
    start=0
    joins=0
    # In a branch d=min_{F(k)=1} min(k,n-k), all classes of radius
    # below d are zero. For p>n/2 its four equations see exactly the
    # two reflected end windows. A single join tests a whole range of d.
    for p,h in [(p,n-p) for p in reversed(P) if n//2<p<=n]+[(12289,center)]:
        if h<start: continue
        data={}
        for k in range(start,h+1):
            w=(-1)**k*(comb(h,k) if p<=n else comb(n,k))%p
            x=(2*k-n)%p
            c=tuple(w*pow(x,j,p)%p for j in range(4))
            for ix,vec in [(k,c)]+([] if k==n-k else
                                 [(n-k,tuple((-1)**((n+j)%2)*c[j] for j in range(4)))]):
                v=roots[ix]
                if v==0 or rad[v]<start: continue
                prev=data.get(v,(0,0,0,0))
                data[v]=tuple((a+b)%p for a,b in zip(prev,vec))
        cutoff=start
        nonzero=sorted(rad[v] for v,c in data.items() if any(c))
        if len(nonzero)>cap: cutoff=nonzero[-cap-1]+1
        items=[(rad[v],c) for v,c in data.items() if rad[v]>=cutoff and any(c)]
        free={rad[v] for v,c in data.items() if rad[v]>=cutoff and not any(c)}
        allowed=possible(items,p)|free
        unresolved.difference_update(set(range(cutoff,h+1))-allowed)
        start=h+1
        joins+=1
    return unresolved,joins

clock=monotonic()
for n in ns:
    rem,joins=run(n)
    print(n,"prime joins",joins,"first-occupied radii excluded",n//2+1-len(rem),
          "unresolved",len(rem),"examples",sorted(rem)[:12],
          "seconds elapsed",round(monotonic()-clock,1),flush=True)
```
