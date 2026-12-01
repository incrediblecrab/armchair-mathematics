```python
from pathlib import Path
src = r'''
from math import comb, prod
from functools import lru_cache
from itertools import product
import numpy as np
@lru_cache(None)
def kernel(k): # (-1)^(k+1) times gamma([k+1]_x), [k+1]_x=1+...+x^k
    return tuple((-1)**(k+1+j)*comb(k-j,j) for j in range(k//2+1))
def accum(a,b,c,scale):
    for i,bi in enumerate(b):
        v=bi*scale
        for j,cj in enumerate(c):
            a[i+j]+=v*cj
def from_levels(level,d,aug):
    a=[0]*((d if aug else d-1)//2+1)
    for s,b in enumerate(level[:d]):
        if any(b):
            k=d-s
            if aug: accum(a,b,kernel(k),1)
            else: accum(a,b,kernel(k-1),-1)
    return a
@lru_cache(None)
def gauss(n,k,q):
    if k==0 or k==n:return 1
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)
def component(kind,r,p):
    def row(i):
        if kind=='U': return [comb(p if i==r else i,j) for j in range(i)]+[1]
        if kind=='P': return [gauss(i,j,p) for j in range(i+1)]
        if kind=='A': return [1]+[p**(i-j)*gauss(i-1,j-1,p) for j in range(1,i+1)]
    return [row(i) for i in range(r+1)]
def product_gammas(tables,cap=None):
    top=tuple(len(t)-1 for t in tables)
    R=sum(top); cap=min(R,cap or R)
    levels=[[0]*(s//2+1) for s in range(cap)]
    F={}
    for u in product(*(range(min(cap-1,i)+1) for i in top)):
        d=sum(u)
        if d>=cap: continue
        if not d: f=[1]
        else:
            local=[[0]*(s//2+1) for s in range(d)]
            for v in product(*(range(i+1) for i in u)):
                if u==v:continue
                n=prod(t[i][j] for t,i,j in zip(tables,u,v))
                b=local[sum(v)]
                for k,x in enumerate(F[v]): b[k]+=n*x
            f=from_levels(local,d,True)
        F[u]=f
        n=prod(t[i][j] for t,i,j in zip(tables,top,u))
        for k,x in enumerate(f): levels[d][k]+=n*x
    return [from_levels(levels,d,False) for d in range(1,cap+1)]
def complex_roots(g):
    g=g[:]
    while len(g)>1 and not g[-1]:g.pop()
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    roots=np.roots([float(v/max(g)) for v in g[::-1]])
    return max(abs(z.imag)/(1e-100+abs(z)) for z in roots)>1e-6
def exactbad(g):
    import sympy as sp
    x=sp.Symbol('x')
    p=sp.Poly.from_list(g[::-1],x)
    return sum(k for _,k in p.intervals())<p.degree()
'''
with open('cfh_probe_helper.py','x') as out:out.write(src)
exec(src)
from random import Random
rng=Random(235)
count=0;bad=None
for _ in range(240):
    spec=[(rng.choice(['U','U','U','P','A']),rng.randint(2,8),rng.choice([2,3,7,30,5000])) for j in range(2)]
    spec=[(k,r,max(p,r) if k=='U' else (p if p in [2,3,7] else 11)) for k,r,p in spec]
    gs=product_gammas([component(*s) for s in spec])
    for d,g in enumerate(gs,1):
        count+=1
        if complex_roots(g) and exactbad(g):bad=(spec,d,g);break
    if bad:break
print("Truncated products tested:",count,"counterexample:",bad)
print("Calibration: ranks 1 through 5 of U(5,9), gamma vectors:",product_gammas([component('U',5,9)]))
```
