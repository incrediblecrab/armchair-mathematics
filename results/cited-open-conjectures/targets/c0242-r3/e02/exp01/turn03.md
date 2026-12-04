```python
from math import comb, isqrt
from functools import lru_cache
from collections import Counter
import numpy as np

ns = [8205,8213,8200,8199,8202,8212,8201,8204,8198,8194,8196,8203,
      8215,8195,8197,8217,8206,8214,8216,8207,8225,8224,8241,8226,
      8240,8227,8250,8228,8229,8251,8249,8255,8248,8254,8267,8246]
P = [p for p in range(3,max(ns)+1,2)
     if all(p%d for d in range(3,isqrt(p)+1,2))]
U = np.uint64
G = U(0x8000800080008000)
L = 0x0001000100010001

def pack(v):
    return U(sum(int(w) << (16*j) for j,w in enumerate(v)))

def sums(cols,p,sgn=1,ternary=False):
    a = np.zeros(1,dtype=np.uint64)
    bias = G-U(p*L)
    def add(a,v):
        z = a+pack(v)
        return z-(((z+bias)&G)>>U(15))*U(p)
    for c in cols:
        plus = add(a,[(sgn*w)%p for w in c])
        if ternary:
            a = np.concatenate((a,plus,add(a,[(-sgn*w)%p for w in c])))
        else:
            a = np.concatenate((a,plus))
    return a

def matching(a,b):
    order = np.argsort(b)
    key = np.append(b[order],U(2**64-1))
    i = np.searchsorted(key,a)
    ok = np.flatnonzero(key[i]==a)
    return ok,order[i[ok]]

@lru_cache(maxsize=256)
def nearprime(p,h):
    cols = [[(-1)**u*comb(h,u)*pow(u,j,p)%p for j in range(4)]
            for u in range(h+1)]
    t = len(cols)//2
    a,b = sums(cols[:t],p,1,True),sums(cols[t:],p,-1,True)
    ia,_ = matching(a,b)
    ib,_ = matching(b,a)
    zero = []
    for off,m,idx in [(0,t,ia),(t,len(cols)-t,ib)]:
        for j in range(m):
            if not np.any((idx//(3**j))%3):
                zero.append(off+j)
    return tuple(zero)

def binary_groups(vs,cols,p):
    m=len(vs)
    if not m: return []
    t=m//2
    a,b=sums(cols[:t],p),sums(cols[t:],p,-1)
    ia,jb=matching(a,b)
    ib,ja=matching(b,a)
    # One mate per compatible half-assignment on BOTH sides suffices:
    # each signature bucket is a Cartesian product.
    models=np.concatenate((ia|(jb<<t),ja|(ib<<t)))
    assert np.any(models==0)
    rep={bytes((len(models)+7)//8):0}
    out=[]
    for j,v in enumerate(vs):
        key=np.packbits((models>>j)&1).tobytes()
        if key in rep: out.append((v,rep[key]))
        else: rep[key]=v
    return out

@lru_cache(maxsize=8192)
def scalar_pairs(p,W):
    m=len(W)
    if m<2 or m>=p+1: return ()
    mask=(1<<p)-1
    def add(s,w): return s|((s<<w)&mask)|(s>>(p-w))
    s,blocks=1,0
    for w in W:
        s=add(s,w)
        if s==mask:
            blocks+=1
            if blocks==3: return ()
            s=1
    out=[]
    seen={}
    for i,a in enumerate(W):
        for j in range(i+1,m):
            b=W[j]; key=tuple(sorted((a,b)))
            if key not in seen:
                s=1; target=1<<(-a%p)
                for k,w in enumerate(W):
                    if k!=i and k!=j:
                        s=add(s,w)
                        if s&target: break
                seen[key]=not (s&target)
            if seen[key]: out.append((i,j))
    return tuple(out)

def lucas_size(n,p):
    s=1
    while n:
        n,d=divmod(n,p)
        s*=d+1
    return s

@lru_cache(maxsize=512)
def row(n,p):
    z=[(0,1)]
    place=1
    while n:
        n,d=divmod(n,p)
        weights=[((-1)**i*comb(d,i))%p for i in range(d+1)]
        z=[(k+i*place,w*b%p) for k,w in z for i,b in enumerate(weights)]
        place*=p
    return z

def run(n,cap=28):
    parent=list(range(n+1))
    count=0
    def root(k):
        while parent[k]!=k:
            parent[k]=parent[parent[k]]
            k=parent[k]
        return k
    def merge(k,l):
        nonlocal count
        a,b=root(k),root(l)
        if a!=b:
            parent[max(a,b)]=min(a,b)
            count+=1
    primes=[p for p in P if p<=n]
    small=sorted((lucas_size(n//p,p),p,n%p) for p in primes if n%p<=3)
    broad=sorted((lucas_size(n,p),p) for p in primes)
    for p in reversed(primes):
        h=n-p
        if h>21: break
        for u in nearprime(p,h): merge(u,p+u)
    seen=set()
    rounds=0
    while True:
        old=count
        rounds+=1
        for size,p,h in small:
            if size-2*count>=p+1: continue
            for u in range(h+1):
                c=Counter()
                for b,w in row(n//p,p): c[root(p*b+u)]+=w
                pairs=[(v,w%p) for v,w in c.items() if w%p]
                for i,j in scalar_pairs(p,tuple(w for v,w in pairs)):
                    merge(pairs[i][0],pairs[j][0])
        for size,p in broad:
            if size>min(2*count+cap+1,800): break
            c={}
            for k,w in row(n,p):
                v=root(k)
                if v==0: continue
                a=c.setdefault(v,[0]*4)
                for j in range(4):
                    a[j]=(a[j]+w)%p
                    w=w*(k%p)%p
            items=sorted((v,tuple(a)) for v,a in c.items() if any(a))
            if not 1<=len(items)<=cap: continue
            stamp=(p,tuple(items))
            if stamp in seen: continue
            seen.add(stamp)
            for x,y in binary_groups([v for v,a in items],[a for v,a in items],p):
                merge(x,y)
        if old==count: break
    roots=[root(i) for i in range(n+1)]
    edge=0
    while 2*edge<=n and roots[edge]==roots[n-edge]==0: edge+=1
    print(n,"free",n-count,"fixed",roots.count(0),"zero edge",edge,
          "rounds",rounds,"binary joins",len(seen),flush=True)

for n in ns:
    run(n)
```
