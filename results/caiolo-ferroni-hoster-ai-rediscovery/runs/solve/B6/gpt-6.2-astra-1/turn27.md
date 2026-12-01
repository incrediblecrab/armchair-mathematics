```python
from functools import cache
from itertools import product
from math import comb, prod, log, exp
import random, numpy as np
from sympy import Poly, Symbol

def rec(r,terms):
    if not r:return (1,), (1,)
    f=[0]*(r+1);h=[0]*r
    for j,N,v in terms:
        s=r-j
        for i,b in enumerate(v):
            a=(-1)**(s+1)*N*b
            for z in range(i,i+s):h[z]+=a
            f[i+s]+=a
    for i,b in enumerate(h):f[i]+=b
    return tuple(f),tuple(h)

@cache
def B(r):
    return rec(r,((j,comb(r,j),B(j)) for j in range(r)))[0]

@cache
def pencil(m,b,c):
    r=b+c+1
    def terms():
        for i in range(b+1):
            for j in range(c+1):
                N=comb(b,i)*comb(c,j)
                yield i+j,N*m**i,B(i+j)
                if i+j+1<r:yield i+j+1,N,pencil(m,i,j)
    return rec(r,terms())[0]

def book(n,ms,bs,R):
    @cache
    def fh(bs,R):
        def terms():
            for vs in product(*(range(v+1) for v in bs)):
                k=sum(vs)
                if k>=R:continue
                N=prod(comb(b,v) for b,v in zip(bs,vs))
                D=prod(m**v for m,v in zip(ms,vs))
                yield k,N*D,B(k)
                if k+1<R:
                    if n>len(ms):yield k+1,N*D*(n-len(ms)),B(k+1)
                    for m,v in zip(ms,vs):
                        yield k+1,N*(D//(m**v)),pencil(m,v,k-v)
                if k+2<R:yield k+2,N,fh(vs,k+2)[0]
        return rec(R,terms())
    return fh(bs,R)[1]

def margin(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):
        g.append(h[j]-sum(comb(d-2*i,j-i)*g[i] for i in range(j)))
    k=len(g)-1;l=(log(g[0])-log(g[-1]))/k
    z=np.roots([exp(log(a)-log(g[0])+l*j) for j,a in reversed(list(enumerate(g)))])
    sep=min(abs(a-b)/max(abs(a),abs(b)) for i,a in enumerate(z) for b in z[:i])
    return float(-sep if any(abs(a.imag)>abs(a)*1e-6 for a in z) else sep),g

rng=random.Random(27402);best={}
for it in range(650):
    c=rng.randrange(1,5)
    bs=[1]*c
    for j in range(rng.randrange(max(0,3-c),18-c)):bs[rng.randrange(c)]+=1
    bs=tuple(bs)
    ms=tuple(rng.choice([2,3,7,31,257,2**20,2**100]) for _ in bs)
    n=rng.choice([max(2,c),max(2,c)+4,257,2**25])
    R=max(5,sum(bs)+2-rng.choice([0,0,1,2,4]))
    h=book(n,ms,bs,R);v,g=margin(h)
    assert h==h[::-1] and (R!=sum(bs)+2 or h[0]==(n-1)*prod(m**b for m,b in zip(ms,bs)))
    if R not in best or v<best[R]:best[R]=v
    if v<0:
        p=Poly.from_list(g[::-1],Symbol("t"))
        if sum(m for _,m in p.intervals())<p.degree():
            print("book counterexample",n,ms,bs,R,h,g);break
else: print("no candidate", {k:round(v,5) for k,v in sorted(best.items())})
```
