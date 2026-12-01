```python
from math import comb
from functools import lru_cache
import random,time,numpy as np,sympy as sp
cache=lru_cache(None)
@cache
def G(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def gl(k,q):
    return 1 if k==0 else gl(k-1,q)*q**(k-1)*(q**k-1)
@cache
def split(a,A,b,B,t,q):
    # Subspaces of dimension t in a+b with no nonempty tight block subset.
    if not a and not b:return int(t==0)
    if t>=A+B:return 0
    if not a or not b:return G(a+b,t,q)
    z=0
    for i in range(min(t,A-1)+1):
        for j in range(min(t-i,B-1)+1):
            c=t-i-j
            if c>min(a-i,b-j):continue
            z+=G(a,i,q)*G(b,j,q)*G(a-i,c,q)*G(b-j,c,q)*gl(c,q)
    return z
@cache
def FH(a,A,b,B,u,r,q):
    # All q-projective points on a+b+u, mapped by independent generic
    # projections from blocks a,b to ranks A,B, then truncated to r.
    if not r:return (1,),(1,)
    rows=[[0]*(k+1) for k in range(r)]
    for S in range(4):
        if (S&1 and not a) or (S&2 and not b):continue
        x,X=(a,A) if S&1 else (0,0)
        y,Y=(b,B) if S&2 else (0,0)
        l=a+b-x-y
        for j in range(min(l+u,r-1-X-Y)+1):
            n=sum(split(a-x,A-X,b-y,B-Y,t,q)*G(u,j-t,q)*q**((l-t)*(j-t))
                  for t in range(max(0,j-u),min(j,l)+1))
            if not n:continue
            k=X+Y+j
            for i,c in enumerate(FH(x,X,y,Y,j,k,q)[0]):rows[k][i]+=n*c
    f=[0]*(r+1);h=[0]*r
    for j,row in enumerate(rows):
        d=r-j;s=(-1)**(d-1);acc=0
        for i in range(r+1):
            if i<=j:acc+=s*row[i]
            if i>d:acc-=s*row[i-d-1]
            f[i]+=acc
            if i<r:h[i]+=acc-(s*row[i-d] if i>=d else 0)
    assert h==h[::-1] and min(h)>0
    return tuple(f),tuple(h)
def gam(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def run():
    rng=random.Random(741);best=(1,None);start=time.time()
    for i in range(22000):
        A=rng.randint(1,8);B=rng.randint(1,8);u=rng.randint(max(0,5-A-B),8)
        r=rng.randint(max(5,A,B),A+B+u);q=rng.choice([2,3,7,32,1024])
        z=(A+rng.randint(1,8),A,B+rng.randint(1,8),B,u,r,q)
        h=FH(*z)[1];g=gam(h);roots=np.roots([c/g[0] for c in g[::-1]])
        if any(abs(x.imag/x.real)>1e-6 for x in roots):
            f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
            if any(v.count_roots(-sp.oo,0)<v.degree() for v,e in f.sqf_list()[1]):
                print("FOUND q-block projections",z,h,g);return
        a=sorted(abs(x) for x in roots); sep=min((v-t)/(v+t) for t,v in zip(a,a[1:]))
        if sep<best[0]:best=sep,z
        if i%500==499:FH.cache_clear();split.cache_clear()
        if time.time()-start>160:break
    print(i+1,"two-block projections",best)
run()
```
