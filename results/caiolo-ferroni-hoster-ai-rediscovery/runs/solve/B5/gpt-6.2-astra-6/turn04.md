```python
# Each run is isolated.  Use rank-selected flags directly, without stored files.
import numpy as np
from functools import lru_cache
from math import comb
from time import monotonic
def ranks(s): return [i+1 for i in range(s.bit_length()) if s>>i&1]
@lru_cache(None)
def product_paths(r,a,b):
    l=[];h=[];offs=[]
    def visit(i,j,m,n,rem):
        if not rem:
            l.append(m);h.append(n);return
        d=rem[0]
        for k in range(max(0,d-b+j),min(d,a-i)+1):
            u,v=i+k,j+d-k
            visit(u,v,m|(1<<(u-1) if 0<u<a else 0),n|(1<<(v-1) if 0<v<b else 0),rem[1:])
    for s in range(1<<(r-1)):
        offs.append(len(l));v=[0]+ranks(s)
        visit(0,0,0,0,tuple(j-i for i,j in zip(v,v[1:])))
    return np.array(offs),np.array(l),np.array(h)
def product(A,a,B,b,r):
    offs,l,h=product_paths(r,a,b)
    return np.add.reduceat(A[l]*B[h],offs)
@lru_cache(None)
def geom(r,q,n=0):
    def ga(b,a):
        if n or q==1: return comb(b,a)
        v=w=1
        for i in range(a): v*=q**(b-i)-1; w*=q**(i+1)-1
        return v//w
    f=np.empty(1<<(r-1),dtype=object);f[0]=1
    for j in range(1,r):
        for s in range(1<<(j-1)):
            i=s.bit_length()
            f[(1<<(j-1))+s]=f[s]*ga((n or r)-i,j-i)
    return f
def gamma(f,r):
    h=f.copy()
    for i in range(r-1):
        m=h.reshape((-1,2,1<<i))
        m[:,1,:]-=m[:,0,:]
    g=[0]*((r-1)//2+1)
    for s in range(1<<(r-2)):
        if not s&(s>>1): g[s.bit_count()]+=h[len(f)-1-s]
    return g
def score(g):
    if len(g)==3: return g[1]**2/(4*g[0]*g[2])-1
    scale=(g[0]/g[-1])**(1/(len(g)-1))
    v=sorted(np.roots([(a/g[0])*scale**i for i,a in enumerate(g)][::-1]),key=lambda x:x.real)
    if any(abs(x.imag)>1e-6 for x in v): return -max(abs(x.imag) for x in v)
    return min(abs(x/y-1) for x,y in zip(v,v[1:]))
assert np.all(product(geom(3,1),3,geom(3,1),3,6)==geom(6,1))
start=monotonic()
for r in (5,6,7,8,9):
    cases=[]
    for a in range(2,r+1):
        for b in range(max(2,r-a),r+1):
            for name,B in [('pg256',geom(b,256)),('pg2',geom(b,2)),('uniform',geom(b,1,512)),('free',geom(b,1))]:
                g=gamma(product(geom(a,256),a,B,b,r),r)
                cases.append((score(g),(a,b,name),g))
    sc,lab,g=min(cases,key=lambda v:v[0])
    print("truncated sums",r,sc,lab,("candidate",g) if sc<0 else "",round(monotonic()-start,1),flush=True)
    product_paths.cache_clear()
```

