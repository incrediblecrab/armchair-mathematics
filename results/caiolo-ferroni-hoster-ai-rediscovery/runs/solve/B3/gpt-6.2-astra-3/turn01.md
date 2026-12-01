```python
from pathlib import Path
src = r'''
from functools import cache
from math import comb, factorial
from itertools import product
import sympy as sp

def add(a,b):
    return tuple((a[i] if i<len(a) else 0)+(b[i] if i<len(b) else 0) for i in range(max(len(a),len(b))))
def scale(a,c):
    return tuple(v*c for v in a)
def mul(a,b):
    o=[0]*(len(a)+len(b)-1)
    for i,u in enumerate(a):
        for j,v in enumerate(b):
            o[i+j]+=u*v
    return tuple(o)
@cache
def g(d):
    return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def top(B,aug=False):
    r=len(B)
    if not r: return (1,)
    p=()
    for i,a in enumerate(B):
        p=add(p,scale(mul(a,g(r-i-1+int(aug))),(-1)**(r-i-1)))
    return p
@cache
def ga(n,k,q):
    if k==0 or k==n: return 1
    if k<0 or k>n: return 0
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)

# Types represented by tuples of proper flat lists by rank;
# each list is (isomorphism type, count); top itself implicit.
catalog=[()]
ids={():0}
def new(rows):
    t=tuple(tuple(sorted((i,c) for i,c in row.items() if c)) for row in rows)
    if t not in ids:
        ids[t]=len(catalog)
        catalog.append(t)
    return ids[t]
@cache
def pg(r,q):
    return new([{pg(j,q):ga(r,j,q)} for j in range(r)])
@cache
def uni(r,n):
    return new([{pg(j,1):comb(n,j)} for j in range(r)])
def allrows(i):
    return catalog[i]+(((i,1),),)
@cache
def prod(a,b):
    if a==0: return b
    if b==0: return a
    if a>b: return prod(b,a)
    r=len(catalog[a])+len(catalog[b])
    rows=[{} for _ in range(r)]
    for i,A in enumerate(allrows(a)):
        for j,B in enumerate(allrows(b)[:r-i]):
            for x,c in A:
                for y,d in B:
                    t=prod(x,y)
                    rows[i+j][t]=rows[i+j].get(t,0)+c*d
    return new(rows)
def trunc(a,r):
    return new([dict(row) for row in catalog[a][:r]])
@cache
def polys(a):
    rows=catalog[a]
    B=[]
    for row in rows:
        t=()
        for i,c in row: t=add(t,scale(polys(i)[1],c))
        B.append(t)
    return top(B),top(B,True)
def disc(a):
    h=polys(a)[0]
    return h[1]*h[1]-4*h[0]*h[2]
'''
Path("cfh_engine.py").write_text(src)
from cfh_engine import *
for q in (1,2,17,257):
    for typ,a in [('PG',pg(5,q)),('plus1',trunc(prod(pg(5,q),pg(1,1)),5)),('twoplanes',trunc(prod(pg(3,q),pg(3,q)),5))]:
        print(q,typ,polys(a)[0],disc(a))
```

