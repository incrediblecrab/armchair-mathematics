```python
from pathlib import Path
Path("searchlib.py").write_text(r'''
import math, functools, itertools, random
import numpy as np
from math import comb, prod
from functools import lru_cache

@lru_cache(None)
def parts(r):
    return [tuple(j-i for i,j in zip([0]+s,s+[r])) for S in range(1<<max(r-1,0))
            for s in [[i for i in range(1,r) if S>>(i-1)&1]]]
def mask(a):
    s=t=0
    for v in a:
        if v:
            if t: s |= 1<<(t-1)
            t+=v
    return s
def rank(f): return len(f).bit_length()
def trunc(f,r): return f[:1<<(r-1)]
def flagh(f):
    b=list(f)
    for i in range(rank(f)-1):
        m=1<<i
        for j in range(len(f)):
            if j&m: b[j]-=b[j-m]
    return b
def gamma(f,aug=False):
    r=rank(f); b=flagh(f)
    g=[0]*((r-1+int(aug))//2+1)
    for t in range(1<<max(0,r-2+int(aug))):
        if not t&(t>>1): g[t.bit_count()]+=b[len(f)-1-t]
    return tuple(g)
def lift(g,d):
    return tuple(sum(a*comb(d-2*i,j-i) for i,a in enumerate(g) if i<=j<=d-i) for j in range(d+1))
def uniform(r,n):
    return tuple(prod(comb(n-sum(a[:i]),a[i]) for i in range(len(a)-1)) for a in parts(r))
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n: return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def PG(r,q):
    return tuple(prod(gauss(r-sum(a[:i]),a[i],q) for i in range(len(a)-1)) for a in parts(r))
@lru_cache(None)
def stirl(n,k):
    if n==k or k==0: return int(n==k)
    return stirl(n-1,k-1)+k*stirl(n-1,k)
def braid(r):
    return tuple(prod(stirl(r+1-sum(a[:i]),r+1-sum(a[:i+1])) for i in range(len(a)-1)) for a in parts(r))
def aff(r,q):
    return tuple(1 if len(a)==1 else q**(r-a[0])*gauss(r-1,a[0]-1,q)*prod(gauss(r-sum(a[:i]),a[i],q) for i in range(1,len(a)-1)) for a in parts(r))
@lru_cache(None)
def prodtab(r,s,t):
    # flags of rank < t in the product; possible subranks of the intermediate flats
    out=[]
    for a in parts(t):
        pairs=[]
        def rec(i,u,v,b,c):
            if i==len(a)-1:
                pairs.append((mask(b+[r-u]),mask(c+[s-v])))
                return
            for j in range(max(0,a[i]+v-s), min(r-u,a[i])+1):
                rec(i+1,u+j,v+a[i]-j,b+[j],c+[a[i]-j])
        rec(0,0,0,[],[])
        from collections import Counter
        out.append(tuple((i,j,m) for (i,j),m in Counter(pairs).items()))
    return out
def mul(f,g,t=None):
    r,s=rank(f),rank(g)
    if r>s: return mul(g,f,t)
    if t is None: t=r+s
    return tuple(sum(f[i]*g[j]*m for i,j,m in pairs) for pairs in prodtab(r,s,t))
def rootscore(g):
    if len(g)<3: return 1
    if len(g)==3: return (g[1]**2-4*g[0]*g[2])/(g[1]**2 or 1)
    # normalize using geometric mean of roots, then look for collisions
    if g[-1]==0: return rootscore(g[:-1])
    logx=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    roots=np.roots([math.exp(math.log(v)-math.log(g[0])+i*logx) if v else 0 for i,v in reversed(list(enumerate(g)))])
    if max(abs(x.imag) for x in roots)>1.e-7: return -max(abs(x.imag) for x in roots)
    a=sorted(-z.real for z in roots)
    return min((v-u)/(u+v) for u,v in zip(a,a[1:]))
''')
from searchlib import *
for f in [uniform(3,4),braid(6),mul(uniform(2,7),PG(3,2))]:
    g=gamma(f); print(rank(f),g,lift(g,rank(f)-1),rootscore(g))
```

