```python
from functools import lru_cache
from math import comb, log, exp
import numpy as np, sympy as sp, random, time
x=sp.symbols('x')
@lru_cache(None)
def Q(n,k,q):
    if k==0 or k==n:return 1
    return Q(n-1,k-1,q)+q**k*Q(n-1,k,q)

# q-paving analogue: start with trunc PG(N-1,q) of rank r, then
# merge all rank-(r-1) flats inside selected k-spaces into hyperplanes.
# This is a geometric lattice if the k-spaces meet in rank at most r-2.
@lru_cache(None)
def F(j,k,q):
    if not j:return (1,)
    f=[0]*(j+1)
    for i in range(j):
        a=(-1)**(j-i+1)*Q(k,i,q)
        for t,c in enumerate(F(i,i,q)):
            for u in range(j-i+1):f[t+u]+=a*c
    return tuple(f)
def gamma(h):
    p=list(h);d=len(h)-1;g=[]
    for i in range(d//2+1):
        a=p[i];g.append(a)
        for u in range(d-2*i+1):p[i+u]-=a*comb(d-2*i,u)
    assert not any(p)
    return g
@lru_cache(None)
def baseline(r,N,q):
    h=[0]*r
    for j in range(r):
        m=(-1)**(r-j+1)*Q(N,j,q)
        for t,c in enumerate(F(j,j,q)):
            for u in range(r-j):h[t+u]+=c*m
    return gamma(h)
@lru_cache(None)
def corr(r,k,q):
    mult=Q(k,r-1,q)
    return gamma([a-mult*b for a,b in zip(F(r-1,k,q),F(r-1,r-1,q))])
def test(g):
    if min(g)<=0:return False
    d=len(g)-1;z=(log(g[0])-log(g[-1]))/d
    co=[exp(log(a)-log(g[0])+i*z) for i,a in enumerate(g)]
    rr=np.roots(co[::-1])
    if all(v.imag==0 and v.real<0 for v in rr):
        rr=sorted(-float(v.real)*exp(z) for v in rr);ok=True
        for j,(a,b) in enumerate(zip(rr,rr[1:]),1):
            n,v=(-((a*b)**0.5)).as_integer_ratio()
            if (-1)**j*sum(c*n**i*v**(d-i) for i,c in enumerate(g))<=0:ok=False;break
        if ok:return True
    p=sp.Poly.from_list(g[::-1],x)
    return sum(m for _,m in p.intervals())==d
rng=random.Random(826411);start=time.monotonic();cases=0
for i in range(6000):
    r=rng.randint(5,19);N=r+rng.randint(1,14);q=rng.choice([2,3,7,31,256])
    k=rng.randint(r,N-1);base=baseline(r,N,q);c=corr(r,k,q)
    lim=Q(N,r-1,q)//Q(k,r-1,q)
    # First explore entire packing bound, including formal histograms:
    # hits outside known constructions would require a separate design.
    m=rng.choice([1,lim,lim-1,rng.randint(0,lim),q**rng.randint(0,(lim.bit_length()-1)//q.bit_length())])
    if not test([a+m*b for a,b in zip(base,c)]):
        print("q-paving candidate (requires verifying hyperplane packing)",r,N,q,k,m,"of",lim,flush=True)
        for t in (1,2,3,lim//2,lim):
            print("  m=",t,"passes",test([a+t*b for a,b in zip(base,c)]))
        break
    cases+=1
    if time.monotonic()-start>200:print("time stop");break
print("checked",cases)
```
