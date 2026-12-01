```python
from math import comb
from functools import lru_cache
import random, time
import numpy as np

# Index flag f-numbers by a mask of the selected proper ranks.
@lru_cache(None)
def coneterms(r):
    # Input rank r, output rank r+1. A cone flat is either a graph of
    # a functional over its projection, or the whole cone over it.
    terms=[]
    for m in range(1<<r):
        S=[i+1 for i in range(r) if m>>i&1]
        ts=[]
        for j in range(len(S)+1):
            ranks=S[:j]+[i-1 for i in S[j:]]
            mask=sum(1<<(i-1) for i in set(ranks) if 0<i<r)
            ts.append((S[j-1] if j else 0,mask))
        terms.append(ts)
    return terms

def cone(f,r,q):
    pw=[q**j for j in range(r+1)]
    return [sum(pw[j]*f[m] for j,m in row) for row in coneterms(r)]

@lru_cache(None)
def gweights(r):
    # Precompute the gamma transform as signed integer weights on flag f.
    n=1<<(r-1)
    w=[[0]*n for _ in range((r-1)//2+1)]
    for s in range(n//2):
        if not s&(s<<1): w[s.bit_count()][n-1-s]+=1
    for v in w:
        for i in range(r-1):
            for m in range(n):
                if not m&(1<<i): v[m]-=v[m|(1<<i)]
    return w

def gam(f,r):
    return [sum(a*b for a,b in zip(w,f)) for w in gweights(r)]

def spacing(g):
    if len(g)<3: return 1.
    # Rescale variable before computing roots.
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=[a/g[0]*scale**i for i,a in enumerate(g)]
    z=np.sort(np.roots(w[::-1]))
    if max(abs(z.imag))>1.e-6: return -1
    return min(np.diff(z.real)/-z.real[:-1])

def uf(r,n):
    out=[]
    for m in range(1<<(r-1)):
        z=1; last=n
        for i in range(r-1,0,-1):
            if (m>>(i-1))&1: z*=comb(last,i); last=i
        out.append(z)
    return out

assert gam(uf(5,5),5)==[1,22,16]
rng=random.Random(236625)
start=time.monotonic(); best=(2,None); count=0
while time.monotonic()-start<51 and count<7000:
    r=rng.randint(2,5); n=rng.choice([r,r+1,r+3,r+10,64])
    f=uf(r,n); ops=[("U",r,n)]
    for _ in range(rng.randint(4,15)):
        if r>=10 or (r>=4 and rng.random()<.30):
            r-=1; f=f[:1<<(r-1)]; ops.append("truncate")
        else:
            q=rng.choice([1,1,2,4,16,256,2**24])
            f=cone(f,r,q); r+=1; ops.append(q)
    if r<5: continue
    g=gam(f,r); s=spacing(g); count+=1
    if s<best[0]: best=s,(ops,g)
    if s<0: break
print("Cone/truncation flag arrays:",count,"closest spacing:",best)
print("q=1 denotes adjoining a coloop; other q-cones require that the input be representable over GF(q). No infeasible array will be used as a matroid.")
```

