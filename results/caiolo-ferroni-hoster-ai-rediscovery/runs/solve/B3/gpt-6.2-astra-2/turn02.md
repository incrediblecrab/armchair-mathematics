```python
from pathlib import Path
Path("search_dual.py").write_text(r'''
from functools import lru_cache
from math import comb
import numpy as np
from itertools import product

@lru_cache(None)
def geom(q,k): # counts by dimension inside a k-dimensional vector space; q=1 is Boolean
    if k==0: return (1,)
    p=geom(q,k-1)
    return (1,)+tuple(p[i-1]+q**i*p[i] for i in range(1,k))+(1,)

@lru_cache(None)
def counts(typ,k):
    kind,q=typ
    if kind=='p': return geom(q,k)
    if kind=='a': # affine geometry, rank k, affine dimension k-1
        return (1,)+tuple(q**(k-j)*geom(q,k-1)[j-1] for j in range(1,k+1))
    if kind=='u': # uniform U_{k,k+q}; lower intervals Boolean
        return tuple(comb(k+q,i) for i in range(k))+(1,)
    raise ValueError(typ)
def sub(typ,k,j):
    return ('p',1) if typ[0]=='u' and j<k else typ

@lru_cache(None)
def bracket(n): # gamma of 1+x+...+x^(n-1)
    return tuple((-1)**i*comb(n-1-i,i) for i in range((n-1)//2+1))

@lru_cache(maxsize=40000)
def polys(spec,r): # truncation to rank r of direct sum of given types and ranks
    if r==0: return ((1,),(1,))
    f=[0]*(r//2+1)
    h=[0]*((r-1)//2+1)
    for js in product(*(range(min(k,r-1)+1) for t,k in spec)):
        j=sum(js)
        if j>=r: continue
        d=r-j
        w=(-1)**(d+1)
        ls=[]
        for (t,k),i in zip(spec,js):
            w*=counts(t,k)[i]
            if i: ls.append((sub(t,k,i),i))
        g=polys(tuple(sorted(ls)),j)[0]
        for a,b in enumerate(g):
            v=w*b
            for z,c in enumerate(bracket(d+1)): f[a+z]+=v*c
            for z,c in enumerate(bracket(d)): h[a+z]+=v*c
    return tuple(f),tuple(h)

def score(h):
    if len(h)<3: return 1000000.
    # min adjacent root gap, scaled logarithmically; negative if not real
    sc=np.exp((np.log(float(h[0]))-np.log(float(h[-1])))/(len(h)-1))
    v=np.array([float(c/h[0])*sc**i for i,c in enumerate(h)])
    roots=np.roots(v[::-1])
    if max(abs(roots.imag))>1.e-6*max(1.,max(abs(roots))): return -1
    s=sorted(abs(roots))
    return min(np.log(b/a) for a,b in zip(s,s[1:]))
''')
from search_dual import *
best={}
for r in range(5,11):
    for a in range(2,r+1):
        for b in sorted({r-a,r-a+1,r-2,r,r+3} - {0,1}):
            for t1,t2 in product([('p',2),('p',7),('p',101),('a',3)], [('p',1),('p',3),('p',101),('u',30),('u',3000)]):
                sp=tuple(sorted(((t1,a),(t2,b))))
                h=polys(sp,r)[1]
                s=score(h)
                if r not in best or s<best[r][0]: best[r]=(s,sp)
                if s<0: print('candidate',r,sp,h);raise SystemExit
print(best)
```
