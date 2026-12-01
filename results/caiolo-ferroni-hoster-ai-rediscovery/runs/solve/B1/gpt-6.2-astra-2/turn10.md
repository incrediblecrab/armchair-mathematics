```python
from functools import cache
from math import comb
import numpy as np
# Construct by adding coloops or taking projective cones over F_q.
# Build interval-minor data recursively. A flat of a cone Y is over a flat F of X,
# either a graph (q^rk F choices) or containing vertex (one choice).
# For graph F: lower=X|F, upper=cone(X/F); otherwise lower=cone(X|F), upper=X/F.
# For coloop: ordinary product.
@cache
def flats(w,q):
    if not w:return {((),()):1}
    d={}
    for (a,b),c in flats(w[:-1],q).items():
        e=w[-1]
        for L,U,v in [(a,canon(b+(e,)),c*(q**len(a) if e else 1)),(canon(a+(e,)),b,c)]:
            d[L,U]=d.get((L,U),0)+v
    return d
def canon(w):
    return (0,)+w[1:] if w else ()
@cache
def mu(w,q):
    if not w:return 1
    return mu(w[:-1],q)*(q**len(w[:-1]) if w[-1] else 1) if False else (-1)**(len(w)+1)*sum((-1)**len(a)*c*mu(a,q) for (a,b),c in flats(w,q).items() if b)
@cache
def H(w,q):
    r=len(w)
    if not r:return (1,)
    h=[mu(w,q)]*r
    for (a,b),c in flats(w,q).items():
        if not a or len(b)<2:continue
        c*=mu(b,q)
        for i,v in enumerate(H(a,q)):
            for j in range(1,len(b)):h[i+j]+=c*v
    return tuple(h)
def test(h):
    d=len(h)-1;g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    if min(g)<=0:return min(g)<0
    n=len(g)-1;s=(g[0]/g[-1])**(1/n)
    return max(abs(z.imag) for z in np.roots([c/g[0]*s**i for i,c in enumerate(g)][::-1]))>1e-5
import itertools,random,time
start=time.time()
for n in range(5,14):
    for w in itertools.product((0,1),repeat=n-1):
        for q in (2,17,1009):
            h=H((0,)+w,q)
            if test(h):print('HIT',w,q,h);quit()
        if time.time()-start>235:print('last',n,w);quit()
    print(n,flush=True)
```

