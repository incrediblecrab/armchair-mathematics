```python
from functools import lru_cache as memo
from math import comb
from itertools import product
import numpy as np, random
# Iterated projective cones, with coloop extension (q=1) and truncation.
# F on lower flats. Evaluating F and H directly at gamma interpolation points
# isn't needed: erase repeated cone steps by grouping the lower interval types.
def fh(lo,r):
    a=[0]*(r+1);b=[0]*r
    for v,c in lo.items():
        f=F(v);d=r-len(v);w=c*(-1)**(d+1)
        for k,t in enumerate(f):
            z=w*t;a[k]+=z
            if k+d+1<=r:a[k+d+1]-=z
            b[k]+=z
            if k+d<r:b[k+d]-=z
    for k in range(1,r+1):a[k]+=a[k-1]
    for k in range(1,r):b[k]+=b[k-1]
    return a,b
@memo(None)
def flats(seq):
    if not seq:return {():1}
    q=seq[-1];out={}
    for v,c in flats(seq[:-1]).items():
        out[v]=out.get(v,0)+c*q**len(v)
        k=v+(q if v else 1,)
        out[k]=out.get(k,0)+c
    return out
@memo(None)
def F(v):
    if not v:return (1,)
    return fh({u:c for u,c in flats(v).items() if len(u)<len(v)},len(v))[0]
def H(v,r):return fh({u:c for u,c in flats(v).items() if len(u)<r},r)[1]
def rt(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):g.append(h[i]-sum(b*comb(d-2*j,i-j) for j,b in enumerate(g)))
    roots=np.roots([b/max(g) for b in reversed(g)])
    return g,roots
random.seed(73)
best=(1e10,None);ns=0
for n in range(5,13):
 for t in range(180):
    # Powers of 2 taken nondecreasing (and 1's inserted freely for coloops)
    q=2;seq=[1]
    for k in range(n-1):
        if random.random()<.48:seq.append(1)
        else:
            if random.random()<.22 and q<2**32:q=q*q
            seq.append(q)
    v=tuple(seq);r=random.randint(max(5,n-3),n)
    g,roots=rt(H(v,r));ns+=1
    if max(abs(roots.imag))>1.e-6:
        print("candidate",r,v,g,roots);raise SystemExit
    roots=sorted(abs(i.real) for i in roots);s=min(b/a for a,b in zip(roots,roots[1:]))
    if s<best[0]:best=s,(r,v)
 if n>=8:flats.cache_clear();F.cache_clear()
print("cone tuples",ns,"closest ratio",best)
```

