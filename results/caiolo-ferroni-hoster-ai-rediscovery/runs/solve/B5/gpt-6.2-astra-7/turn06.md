```python
from math import comb
from functools import lru_cache
import random,time
import numpy as np

def C(n,k):
    return comb(n,k) if 0<=k<=n else 0

@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n: return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# Elongation by k of a projective/affine/uniform geometry, possibly
# truncated BEFORE elongation and/or afterwards. Rank of elongation:
# r'(X)=min(|X|,r(X)+k). Truncation does not affect lower flag numbers.
def elong(r,D,q,k,aff,R):
    n=[0]+[(q**(i-1) if aff else (q**i-1)//(q-1)) for i in range(1,r)]
    n += [q**(D-1) if aff else (q**D-1)//(q-1)]
    dims=list(range(r))+[D]
    lower=[[1 if j==0 or i==j else
            (Q(dims[i]-1,j-1,q)*q**(dims[i]-j) if aff else Q(dims[i],j,q))
            for j in range(i+1)] for i in range(r+1)]
    rank=[min(n[i],i+k) for i in range(r+1)]
    # span[i][a]: a-subsets with closure equal to a specified rank-i flat.
    span=[]; boolean=[]; ff=[]
    for i in range(r+1):
        span.append([C(n[i],a)-sum(lower[i][j]*span[j][a] for j in range(i))
                     for a in range(R)])
        boolean.append([sum(lower[i][j]*span[j][a] for j in range(i+1) if a-j<k)
                       +sum(lower[i][j] for j in range(i+1) if a-j==k and n[j]==a)
                       for a in range(R)])
        f=[1]
        for m in range(1,1<<max(0,min(R,rank[i])-1)):
            a=m.bit_length(); s=m^(1<<(a-1))
            v=boolean[i][a]*boolflag(a,s)
            for j in range(1,i):
                if rank[j]==a and n[j]>a:
                    v+=lower[i][j]*ff[j][s]
            f.append(v)
        ff.append(f)
    return ff[-1]

@lru_cache(None)
def boolflag(a,s):
    if s==0: return 1
    j=s.bit_length()
    return C(a,j)*boolflag(j,s^(1<<(j-1)))

@lru_cache(None)
def gw(r):
    n=1<<(r-1)
    w=[[0]*n for _ in range((r-1)//2+1)]
    for s in range(n//2):
        if not s&(s<<1): w[s.bit_count()][n-1-s]+=1
    for v in w:
        for i in range(r-1):
            for m in range(n):
                if not m&(1<<i): v[m]-=v[m|(1<<i)]
    return w

def gamma(f,r):
    return [sum(a*b for a,b in zip(w,f)) for w in gw(r)]

def gap(g):
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    w=[a/g[0]*scale**i for i,a in enumerate(g)]
    z=np.sort(np.roots(w[::-1]))
    if max(abs(z.imag))>1.e-7: return -1
    return min(np.diff(z.real)/-z.real[:-1])

G=elong(3,3,2,1,False,4)
assert G[1]==7 and G[2]==21 and G[4]==28, G
rng=random.Random(31006); start=time.monotonic(); best=(2,None); run=0
while run<3500 and time.monotonic()-start<70:
    r=rng.randint(3,10); D=r+rng.choice([0,0,0,1,4,10])
    q=rng.choice([2,3,5,11,101,2**12,2**20]); k=rng.randrange(7)
    if r+k<5: continue
    aff=rng.choice([False,True]); R=rng.randint(5,min(13,r+k))
    if (q**(D-1) if aff else (q**D-1)//(q-1))<R: continue
    f=elong(r,D,q,k,aff,R)
    g=gamma(f,R); s=gap(g); run+=1
    if s<best[0]: best=s,((r,D,q,k,aff,R),g)
    if s<0: break
print("Truncated elongations:",run,"closest relative gap:",best)
```
