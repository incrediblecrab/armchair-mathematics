```python
from pathlib import Path
src = '''
from math import comb
from collections import Counter
from functools import lru_cache as cache0
import numpy as np
cache=cache0(None)
types=[()]
ranks=[0]
idx={():0}
def add(c,r):
    t=tuple(sorted((i,v) for i,v in c.items() if v))
    if t not in idx:
        idx[t]=len(types);types.append(t);ranks.append(r)
    i=idx[t]
    assert ranks[i]==r
    return i
def full(a):
    return (*types[a],(a,1))
@cache
def B(r):
    if not r:return 0
    return add({B(i):comb(r,i) for i in range(r)},r)
@cache
def pg(r,q):
    if not r:return 0
    c={};v=1
    for i in range(r):
        c[pg(i,q)]=v
        v=v*(q**(r-i)-1)//(q**(i+1)-1)
    return add(c,r)
@cache
def U(r,n):
    if not r:return 0
    return add({B(i):comb(n,i) for i in range(r) if i or not i},r)
@cache
def prod(a,b):
    if a>b:return prod(b,a)
    if a==0:return b
    c=Counter()
    for i,v in full(a):
        for j,w in full(b):
            if (i,j)!=(a,b):c[prod(i,j)]+=v*w
    return add(c,ranks[a]+ranks[b])
@cache
def trunc(a,r):
    if ranks[a]==r:return a
    if not r:return 0
    assert 0<r<ranks[a]
    return add({i:v for i,v in types[a] if ranks[i]<r},r)
@cache
def gp(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def accum(c,A,B,v):
    for i,x in enumerate(A):
        for j,y in enumerate(B):
            c[i+j]+=x*y*v
@cache
def fg(a):
    r=ranks[a]
    if not r:return (1,)
    c=[0]*(r//2+1)
    for i,v in types[a]:
        d=r-ranks[i]
        accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    return tuple(c)
@cache
def hg(a):
    r=ranks[a]
    if not r:return (1,)
    # F* of the poset with a new top is x H* of the original
    c=[0]*((r+1)//2+1)
    for i,v in full(a):
        d=r+1-ranks[i]
        accum(c,fg(i),gp(d),(-1)**(d+1)*v)
    assert c[0]==0
    return tuple(c[1:])
def roots(g):
    if len(g)<2 or g[-1]==0:return np.roots(list(reversed(g)))
    # rescale roots so their product has magnitude one
    import math
    la=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    a=[math.exp(math.log(v)-math.log(g[0])+i*la) if v else 0 for i,v in enumerate(g)]
    return np.roots(a[::-1])
def check(p):
    z=roots(hg(p))
    return any(abs(v.imag)>1e-6 for v in z)
'''
Path('cfh_search.py').write_text(src)
from cfh_search import *
for a in [U(3,4),B(6),pg(6,2),pg(6,1009)]:
    print(ranks[a],hg(a),roots(hg(a)))
```

