```python
from math import comb,prod
from functools import lru_cache as C
from itertools import product
import numpy as np, sympy as sp, random, time
@C(None)
def ga(n,k,q):
    if k==0 or k==n:return 1
    return ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
@C(None)
def W(f):
    t,n,q=f
    if t=='P':return [ga(n,k,q) for k in range(n+1)]
    if t=='A':return [1]+[ga(n-1,k-1,q)*q**(n-k) for k in range(1,n+1)]
    return [comb(q,k) for k in range(n)]+[1]
def sub(f,j):
    t,n,q=f
    if t=='U' and j<n:return ('P',j,1)
    return (t,j,q)
@C(None)
def Q(f):
    w=W(f);n=f[1]; q=[0]*n+[1]
    for j in range(n):
        for k,z in enumerate(Q(sub(f,j))):
            q[k]-=w[j]*z
    return q
@C(None)
def vecs(u):
    return list(product(*(range(n+1) for n in u)))
@C(None)
def part(fs,v):
    return tuple(sorted(sub(f,i) for f,i in zip(fs,v) if i))
@C(None)
def H(fs):
    if not fs:return (1,)
    u=tuple(f[1] for f in fs); n=sum(u)
    h=[0]*n
    for v in vecs(u):
        j=sum(v);d=n-j
        if d<2 and j:continue
        z=(-1)**d * prod(Q(f)[k] for f,k in zip(fs,v))
        if not j:h[0]=z
        a=H(part(fs,v))
        for t,val in enumerate(a):
            for i in range(1,d):h[t+i]+=z*val
    return tuple(h)
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for i,z in enumerate(a):
        for j,t in enumerate(b):c[i+j]+=z*t
    return c
@C(None)
def coeff(f,i):
    return [W(f)[j]*Q(sub(f,j))[i] for j in range(i,f[1]+1)]
def trunc(fs):
    u=tuple(f[1] for f in fs);n=sum(u)
    hs=[[0]*i for i in range(n+1)]
    for v in vecs(u):
        k=sum(v)
        if k==n:continue
        a=H(part(fs,v)); c=[1]
        for f,i in zip(fs,v):c=conv(c,coeff(f,i))
        z=0; b=[0]*(n+1)
        for d in range(1,n-k+1):
            z+=c[d-1]
            if d>1:
                for i,val in enumerate(a): b[d-1+i]+=val
            h=hs[k+d];s=(-1)**(d+1)*z
            if k==0:h[0]=s
            for i,val in enumerate(b[:len(h)]):h[i]+=s*val
    return hs
def gamma(h):
    d=len(h)-1;g=[]
    assert h==h[::-1]
    for i in range(d//2+1):g.append(h[i]-sum(z*comb(d-2*j,i-j) for j,z in enumerate(g)))
    return g
def check(fs):
    for r,h in enumerate(trunc(fs)):
        if r<5:continue
        g=gamma(h);n=len(g)-1
        a=(g[0]/g[-1])**(1/n)
        roots=np.roots([z/g[0]*a**i for i,z in enumerate(g)][::-1])
        if max(abs(roots.imag))>0.00001:
            p=sp.Poly.from_list(g[::-1],sp.Symbol('x')).sqf_part()
            if p.count_roots(-sp.oo,0)!=p.degree():
                print("FOUND",fs,r,h,g,flush=True);return False
    return True
random.seed(9);start=time.time()
for i in range(6000):
    fs=[]
    for j in range(random.randint(2,3)):
        t=random.choice(['P','A','U'])
        n=random.randint(2,7)
        q=random.choice([2,3,7,23,127,997,65537]) if t!='U' else n+random.choice([1,3,12,100,10000])
        fs.append((t,n,q))
    if not check(tuple(sorted(fs))) or time.time()-start>175:break
    if i%150==0: H.cache_clear();part.cache_clear()
print(i,round(time.time()-start,1))
```
