```python
from functools import lru_cache
from math import comb,factorial
from collections import Counter
import numpy as np, sympy as sp, random, time
C=lru_cache(None)
rk=[0]; subs=[()]; ix={():0}
def node(c):
    k=tuple(sorted((i,int(n)) for i,n in c.items() if n))
    if k not in ix:
        ix[k]=len(rk);rk.append(max(rk[i] for i,n in k)+1);subs.append(k)
    return ix[k]
def terms(a): return subs[a]+((a,1),)
@C
def prod(a,b):
    if not a:return b
    if not b:return a
    if a>b:return prod(b,a)
    c=Counter()
    for i,n in terms(a):
        for j,m in terms(b):
            if (i,j)!=(a,b):c[prod(i,j)]+=n*m
    return node(c)
@C
def cone(a,q):
    c=Counter()
    for i,n in terms(a):
        c[i]+=n*q**rk[i]
        if i!=a:c[cone(i,q)]+=n
    return node(c)
@C
def trim(a,r):
    return node({i:n for i,n in subs[a] if rk[i]<r}) if rk[a]>r else a
@C
def P(r,q):return cone(P(r-1,q),q) if r else 0
@C
def U(r,n):return node({P(j,1):comb(n,j) for j in range(r)}) if r else 0
@C
def FH(a):
    if not a:return (1,),(1,)
    r=rk[a];f=[0]*(r+1);h=[0]*(r+1)
    for i,n in subs[a]:
        v,_=FH(i); d=r-rk[i];n*=(-1)**d
        for j,b in enumerate(v):
            u=b*n;h[j+d]+=u
            for k in range(j,j+d+1):f[k]-=u
    h=[x+y for x,y in zip(f,h)][:-1]
    return tuple(f),tuple(h)
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(b*comb(d-2*i,j-i) for i,b in enumerate(g)))
    return g
def gap(g):
    if len(g)<3:return 1e99
    s=(g[0]/g[-1])**(1/(len(g)-1))
    v=[(a/g[0])*s**i for i,a in enumerate(g)]
    roots=np.roots(v[::-1]);z=sorted(abs(i) for i in roots)
    if max(abs(x.imag) for x in roots)>1e-8:
        x=sp.Symbol("x");p=sp.Poly.from_list(g[::-1],x)
        if any(t.count_roots(-sp.oo,0)<t.degree() for t,m in p.sqf_list()[1]):return -1
    return min(b/a for a,b in zip(z,z[1:]))
rng=random.Random(30131);best={};start=time.time()
def single(r):
    e=rng.choice([1,2,3,7,31,256,2**16])
    if rng.randrange(2):return P(r,e),f"P({r},{e})"
    n=rng.choice([r,r+1,2*r,10*r,100*r,10**5])
    return U(r,n),f"U({r},{n})"
for z in range(25000):
    r=rng.randint(5,14);a,desc=single(rng.randint(2,r))
    for j in range(rng.randint(1,5)):
        k=rng.randint(1,max(1,r+1-rk[a]));b,bd=single(k)
        if rng.randrange(3)==0:
            q=rng.choice([1,2,7,31,256,2**12])
            a=cone(a,q);desc=f"C{q}({desc})"
        else:a=prod(a,b);desc=f"({desc}*{bd})"
        k=rng.randint(max(2,rk[a]-3),rk[a]);a=trim(a,k);desc=f"t{k}{desc}"
    if rk[a]>=5:
        g=gamma(FH(a)[1]);v=gap(g)
        if v<best.get(rk[a],(1e99,))[0]:
            best[rk[a]]=v,desc
            if v<0: print("CANDIDATE",desc,g,flush=True);break
    if len(rk)>160000 or time.time()-start>160:break
print(z,len(rk),round(time.time()-start,1),sorted(best.items()))
```

