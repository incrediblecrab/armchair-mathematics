```python
from pathlib import Path
from math import comb
from functools import lru_cache
from collections import Counter
import itertools, numpy as np
p=Path('/tmp/cfh_cn7b6vb2/ranksearch.py')
a=p.with_name('flags.py')
a.write_text(r'''
from functools import lru_cache
from collections import Counter
from math import comb, log, exp
import numpy as np
cache=lru_cache(None)
def pg(r,q=1): return ('p',r,q) if r>=2 else ('p',r,1)
def rank(m): return m[1]
def cut(m,k):
    if k>=rank(m): return m
    if k<2: return pg(k)
    if m[0]=='t': return cut(m[2],k)
    return ('t',k,m)
def cone(m,q):
    if rank(m)<=1 or m[0]=='p' and m[2]==q: return pg(rank(m)+1,q)
    return ('c',rank(m)+1,m,q)
def join(m,n):
    if rank(m)==0: return n
    if rank(n)==0: return m
    if m[0]==n[0]=='p' and m[2]==n[2]==1: return pg(rank(m)+rank(n))
    if m>n: m,n=n,m
    return ('d',rank(m)+rank(n),m,n)
@cache
def gauss(n,k,q):
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
@cache
def level(m,k):
    r=rank(m)
    if k==0 or k==r: return ((pg(0) if k==0 else m,1),)
    t=m[0]
    if t=='p':
        q=m[2]
        return ((pg(k,q),gauss(r,k,q)),)
    if t=='t': return level(m[2],k)
    z=Counter()
    if t=='c':
        n,q=m[2:]
        for b,v in level(n,k): z[b]+=v*q**k
        for b,v in level(n,k-1): z[cone(b,q)]+=v
    elif t=='d':
        n,o=m[2:]
        for j in range(max(0,k-rank(o)),min(k,rank(n))+1):
            for b,v in level(n,j):
                for c,w in level(o,k-j): z[join(b,c)]+=v*w
    else: raise ValueError(m)
    return tuple(z.items())
@cache
def aug(m):
    r=rank(m)
    if r==0: return (1,)
    out=[0]*(r+1)
    for k in range(r):
        pol=[0]*(k+1)
        for b,v in level(m,k):
            for i,g in enumerate(aug(b)): pol[i]+=v*g
        sign=(-1)**(r-k-1)
        for i,g in enumerate(pol):
            for j in range(r-k+1): out[i+j]+=sign*g
    return tuple(out)
def both(m):
    r=rank(m)
    f=aug(m)
    if r==0: return (1,),(1,)
    h=list(f)
    for k in range(r):
        sign=(-1)**(r-k)
        for b,v in level(m,k):
            for i,g in enumerate(aug(b)): h[i]+=sign*g*v
    assert h[0]==0 and h[1:]==h[:0:-1]
    return tuple(h[1:]),f
def tog(h):
    d=len(h)-1
    out=[]
    for i in range(d//2+1):
        out.append(h[i]-sum(comb(d-2*j,i-j)*v for j,v in enumerate(out)))
    return tuple(out)
def quality(g):
    if len(g)<3: return 1.0,False
    scale=(log(g[0])-log(g[-1]))/(len(g)-1)
    cs=[exp(log(a)-log(g[0])+i*scale) for i,a in enumerate(g)]
    roots=np.sort(np.roots(cs[::-1]))
    bad=max(abs(z.imag)/(1+abs(z.real)) for z in roots)>1e-6
    return min(abs(roots[i]/roots[i+1]-1) for i in range(len(roots)-1)),bad
''')
exec(a.read_text())
print("PG examples",[(r,tog(both(pg(r,4))[0])) for r in (5,6,7)])
best=(100,None); n=0
for r in (5,6,7,8,9,10,12):
    for k in (2,3,4,r-1,r,r+2):
        for j in (2,r//2,r,r+1):
            for q,v in [(2,2),(3,7),(2,101),(101,101),(64,3),(1009,17)]:
                m=cut(join(pg(k,q),pg(j,v)),r)
                g=tog(both(m)[0]); score,bad=quality(g); n+=1
                if score<best[0] and len(g)>=3: best=score,(m,g)
                if bad: print("candidate",m,g); raise SystemExit
print("tested",n,"best",best)
```

