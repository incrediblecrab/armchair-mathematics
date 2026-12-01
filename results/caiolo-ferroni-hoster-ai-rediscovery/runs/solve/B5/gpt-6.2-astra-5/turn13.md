```python
from math import comb, factorial, gcd
from functools import lru_cache
from fractions import Fraction
import numpy as np
from itertools import combinations
# Average the flag-h descent interpretation over uniformly random ground-set
# orders. On a given maximal flag the label sequence is the sequence of
# minima of disjoint blocks of sizes b[0],...,b[r-1]. These are compared
# according to their order in a size-biased random permutation of the blocks.
@lru_cache(None)
def terms(r):
    coeff={}
    for s in range(1<<(r-2)):
        if s&(s>>1):continue
        j=s.bit_count();t=s
        while True:
            out=coeff.setdefault(t,[0]*((r-1)//2+1))
            out[j]+=(-1)**(j-t.bit_count())
            if not t:break
            t=(t-1)&s
    return [(tuple([0]+[k for k in range(1,r-1) if t>>(k-1)&1]+[r]),
             [(j,x) for j,x in enumerate(v) if x]) for t,v in coeff.items()]
def gam(n,r,cuts):
    pre=(0,)+cuts+(n,)
    denom=[[1]*(r+1) for _ in range(r)]
    for i in range(r):
        for j in range(i+1,r+1):denom[i][j]=denom[i][j-1]*(pre[j]-pre[i])
    g=[0]*((r-1)//2+1);fac=factorial(n)
    for ends,v in terms(r):
        h=1
        for a,b in zip(ends,ends[1:]):h*=denom[a][b]
        w=fac//h
        for j,x in v:g[j]+=x*w
    return tuple(g)
def witness(n,r):
    G={gam(n,r,cuts) for cuts in combinations(range(1,n),r-1)}
    m=(r-1)//2
    lows=[-float('inf')]*(m-1);highs=[0]*(m-1)
    for g in G:
        assert min(g)>0
        z=np.sort(np.roots(g[::-1]))
        if max(abs(x.imag) for x in z)>1e-8:return None
        for i in range(m-1):
            lows[i]=max(lows[i],z[i].real);highs[i]=min(highs[i],z[i+1].real)
    if any(a>=b for a,b in zip(lows,highs)):return None
    tests=[]
    for a,b in zip(lows,highs):
        v=(a+b)/2
        for d in [1,2,3,4,5,6,8,10,16,30,100,1000,10**6,10**9]:
            h=Fraction(v).limit_denominator(d)
            if a<float(h)<b:break
        tests.append(h)
    for i,h in enumerate(tests):
        u,v=h.as_integer_ratio()
        if not all((-1)**(m-1-i)*sum(x*u**j*v**(m-j) for j,x in enumerate(g))>0 for g in G):return None
    return tuple(str(h) for h in tests)
import time
start=time.monotonic()
for n in [9,10,11,12,13,14,15]:
    W={}
    for r in range(5,n+1):
        W[r]=witness(n,r)
        if time.monotonic()-start>190:break
    print("n =",n,"common separators by rank:",W,flush=True)
    if None in W.values() or time.monotonic()-start>170:break
```
