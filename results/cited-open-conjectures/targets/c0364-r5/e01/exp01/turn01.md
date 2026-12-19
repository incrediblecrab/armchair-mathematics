```python
from itertools import product
from collections import Counter
from functools import cache
from math import prod
import numpy as np

@cache
def four(n):
    return [(a,b,c,n-a-b-c) for a in range(n+1)
            for b in range(n-a+1) for c in range(n-a-b+1)]

@cache
def crossing(d):
    # The three 2-by-2 blocks go from pair 1 to 2, 1 to 3, and 2 to 3.
    blocks = [(a,b,c) for k in range(d+1) for b in four(k)
              for a in four(d-k) for c in four(d-k)]
    x = np.zeros((len(blocks),6,6),dtype=np.int16)
    for k,(i,j) in enumerate(((0,2),(0,4),(2,4))):
        x[:,i:i+2,j:j+2] = np.array([v[k] for v in blocks]).reshape(-1,2,2)
    return x

def demands(s,M):
    x = crossing(M*s[2]).copy()
    ok = np.ones(len(x),dtype=bool)
    for k in (1,3,5):
        z = M*s[k] - x[:,:k,k:].sum(axis=(1,2))
        x[:,k-1,k] = z
        ok &= z >= 0
    x = x[ok]
    C,L = [],[]
    for i in range(5):
        # Column strictness before the full-row comparison (nu_i >= nu_{i+1}).
        C.append(np.maximum.reduce([
            x[:,:h+1,i+1].sum(axis=1) - x[:,:h,i].sum(axis=1)
            for h in range(i+1)]))
        # Lattice-word inequality in terms of unused suffixes of the content.
        L.append(np.maximum.reduce([
            x[:,i,j:].sum(axis=1) - x[:,i+1,j+1:].sum(axis=1)
            for j in range(i+1,6)]))
    # At j=i+1 the lattice inequality orders successive diagonals. The
    # last diagonal is mu_6, so there is no separate diagonal positivity test.
    return len(x),C,L

def bits(v):
    return int.from_bytes(np.packbits(v,bitorder="little").tobytes(),"little")

def parts(g):
    return tuple(sum(g[j:]) for j in range(6))

def triple(s,gaps):
    u,v = zip(*gaps)
    la,mu = parts(u),parts(v)
    nu = tuple(la[j]+mu[j]+s[j]-s[j+1] for j in range(6))
    return la,mu,nu

def direct(la,mu,nu,M):
    s=[0]
    for a,b,c in zip(la,mu,nu):
        s.append(s[-1]+a+b-c)
    assert s[2]==s[4] and s[-1]==0
    n,C,L=demands(s,M)
    ok=np.ones(n,dtype=bool)
    for j in range(5):
        ok &= (C[j]<=M*(la[j]-la[j+1])) & (L[j]<=M*(mu[j]-mu[j+1]))
    return int(ok.sum())

control=((2,2,1,1,0,0),(8,6,5,3,2,0),(9,8,6,4,2,1))
print("control F(1),F(2),F(3):", [direct(*control,m) for m in (1,2,3)])
assert direct(*control,1)==3 and direct(*control,2)==6
print("crossing-array sizes:",[(d,len(crossing(d))) for d in (1,2,4)])

def scan(s,G):
    D=[demands(s,m) for m in (1,2)]
    init=tuple((1<<n)-1 for n,C,L in D)
    choices=[]
    sizes=[]
    for j in range(5):
        tables=[]
        for m,(n,C,L) in enumerate(D,1):
            tables.append(([bits(C[j]<=m*g) for g in range(G+1)],
                           [bits(L[j]<=m*g) for g in range(G+1)]))
        opts={}
        size=0
        for u,v in product(range(G+1),repeat=2):
            if u+v < 2*s[j+1]-s[j]-s[j+2]:
                continue
            size+=1
            key=tuple(a[u]&b[v] for a,b in tables)
            count,_=opts.get(key,(0,None))
            opts[key]=(count+1,(u,v))
        sizes.append(size)
        choices.append(opts)
    # Merge choices only if they retain exactly the same arrays at BOTH scales.
    states={init:(1,())}
    for opts in choices:
        nxt={}
        for (p,q),(n,path) in states.items():
            for (a,b),(w,uv) in opts.items():
                h=p&a
                if h.bit_count()<3:
                    continue
                key=(h,q&b)
                if key in nxt:
                    old,rep=nxt[key]
                    nxt[key]=(old+n*w,rep)
                else:
                    nxt[key]=(n*w,path+(uv,))
        states=nxt
    hist=Counter()
    examples={}
    for (p,q),(n,path) in states.items():
        if p.bit_count()==3:
            f=q.bit_count()
            hist[f]+=n
            examples.setdefault(f,triple(s,path))
    return prod(sizes),hist,examples

for t in (1,2):
    hist,examples,total=Counter(),{},0
    for a,b,c in product(range(5),repeat=3):
        s=(0,a,t,b,t,c,0)
        n,h,e=scan(s,3)
        total+=n
        hist.update(h)
        for f,w in e.items():
            examples.setdefault(f,w)
    print("cuts", (t,t), "partition triples",total,
          "F(2) histogram conditional on F(1)=3",dict(sorted(hist.items())),
          "witness per F(2)",examples,flush=True)
```
