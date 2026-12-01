```python
from functools import cache
from math import comb, prod
import numpy as np, random, time
# Iterated projective cones, including the direct-sum-with-a-coloop option (v=1).
def canonical(w):
    return (1,)+w[1:] if w else ()
@cache
def flats(w):
    if not w:return {((),()):1}
    v=w[-1];d={}
    for (a,b),c in flats(w[:-1]).items():
        for l,u,m in [(a,canonical(b+(v,)),c*v**len(a)),(canonical(a+(v,)),b,c)]:
            d[l,u]=d.get((l,u),0)+m
    return d
@cache
def mu(w):
    return prod(x**i for i,x in enumerate(w))
@cache
def H(w):
    r=len(w)
    if not r:return (1,)
    h=[mu(w)]*r
    for (a,b),c in flats(w).items():
        if not a or len(b)<2:continue
        c*=mu(b)
        for i,v in enumerate(H(a)):
            for j in range(1,len(b)):h[i+j]+=c*v
    return tuple(h)
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    if len(g)<3:return False
    if len(g)==3:return g[1]**2<4*g[0]*g[2]
    if len(g)==4:
        a,b,c,d=g[::-1];return 18*a*b*c*d-4*b**3*d+b*b*c*c-4*a*c**3-27*a*a*d*d<0
    n=len(g)-1;s=(g[0]/g[-1])**(1/n)
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-5
rng=random.Random(926)
start=time.monotonic()
for it in range(12000):
    r=rng.randint(5,14)
    v=2;w=[1]
    for i in range(1,r):
        if rng.random()<.45:w.append(1)
        else:
            if v<65536 and rng.random()<.25:v=v*v
            w.append(v)
    h=H(tuple(w))
    if test(h):
        print('HIT',w,h);break
    if it%100==0:
        print(it,flush=True)
        flats.cache_clear();H.cache_clear()
    if time.monotonic()-start>200:break
```

