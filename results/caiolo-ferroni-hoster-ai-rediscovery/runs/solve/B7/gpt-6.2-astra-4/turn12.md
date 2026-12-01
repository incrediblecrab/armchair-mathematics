```python
from math import comb
from functools import lru_cache
import random,time,numpy as np,sympy as sp
cache=lru_cache(None)
@cache
def G(n,k,q):
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def pg(r,q):
    return fh((),r,q)
@cache
def fh(z,r,q):
    # z = ((ambient block size, cumulative rank cap), ...), followed
    # by a free block of size r, before the final (optional) truncation.
    a=sum(d for d,c in z)+r
    rk=(z[-1][1] if z else 0)+r
    return truncfh(z,r,q,rk)
@cache
def truncfh(z,b,q,R):
    if not R:return (1,),(1,)
    rows=[[0]*(k+1) for k in range(R)]
    # For each flat, pin the largest maximizing i for dim(F intersect V_i)-c_i.
    # F contains V_i. Relative to V_i, the further intersections must
    # have dimensions strictly below their residual caps. Below F we thus
    # retain exactly the prefix i of constraints plus a free block.
    for i in range(len(z)+1):
        m0=z[i-1][1] if i else 0
        if m0>=R:break
        dp={0:1};a=0
        for d,c in z[i:]+((b,10**9),):
            nd={}
            for t,n in dp.items():
                for j in range(min(d,R-1-m0-t,c-1-m0-t)+1):
                    nd[t+j]=nd.get(t+j,0)+n*G(d,j,q)*q**((a-t)*j)
            dp=nd;a+=d
        for j,n in dp.items():
            v=fh(z[:i],j,q)[0]
            for k,c in enumerate(v):rows[m0+j][k]+=n*c
    f=[0]*(R+1);h=[0]*R
    for j,row in enumerate(rows):
        gap=R-j;sg=(-1)**(gap-1);acc=0
        for k in range(R+1):
            if k<=j:acc+=row[k]*sg
            if k>gap:acc-=row[k-gap-1]*sg
            f[k]+=acc
            if k<R:h[k]+=acc-(row[k-gap]*sg if k>=gap else 0)
    return tuple(f),tuple(h)
def gam(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):g.append(p[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def search():
    rng=random.Random(9217);best=(1,None);start=time.time()
    for i in range(45000):
        r=rng.randint(5,18); q=rng.choice([2,3,7,32,1024])
        z=[]; s=0
        while s<r-1:
            t=rng.randint(1,r-s)
            if t==r-s:break
            z.append((t+rng.choice([1,1,2,3,4,8]),s+t));s+=t
        b=r-s+rng.randrange(4)
        args=(tuple(z),b,q,r)
        p=truncfh(*args)[1];g=gam(p)
        roots=np.roots([c/g[0] for c in g[::-1]])
        if any(abs(x.imag/x.real)>1e-6 for x in roots):
            f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            if any(v.count_roots(-sp.oo,0)<v.degree() for v,e in f.sqf_list()[1]):
                print("FOUND q-nested",args,p,g);return
        a=sorted(abs(x) for x in roots); sep=min((v-u)/(v+u) for u,v in zip(a,a[1:]))
        if sep<best[0]:best=sep,args
        if i%100==99:fh.cache_clear();truncfh.cache_clear()
        if time.time()-start>160:break
    print(i+1,"q-nested cases",best)
search()
```
