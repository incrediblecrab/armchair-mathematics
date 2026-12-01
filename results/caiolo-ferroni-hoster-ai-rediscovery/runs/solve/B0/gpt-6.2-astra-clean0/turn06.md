```python
from math import comb,log,exp,prod
from itertools import product
from functools import lru_cache
import random,time,numpy as np,sympy as sp
rng=random.Random(67171)
@lru_cache(None)
def Q(n,k,q):
    if q==1:return comb(n,k)
    return prod(q**v-1 for v in range(n-k+1,n+1))//prod(q**v-1 for v in range(1,k+1))
def calc(d,sub,top):
    if d==0:return [1]
    row=[0]*(d+2)
    for k,c,p in sub:
        u=c if k%2 else -c
        for j,b in enumerate(p):
            z=u*b;row[j]+=z;row[j+k+1]-=z
    for j in range(1,d+1):row[j]+=row[j-1]
    if not top:return row[:d+1]
    for k,c,p in sub:
        u=-c if k%2 else c
        for j,b in enumerate(p):row[j+k]+=u*b
    assert row[d]==0 and row[:d]==row[d-1::-1]
    return row[:d]
def glued(dims,qs,c,keep,tr):
    # union of PG branches overlapping in a common rank-c space.
    # Retain all common points or delete them; for c>1 all fields equal.
    rc=sum(dims)+c
    @lru_cache(None)
    def f(dims,c,top):
        rank=tr if top else sum(dims)+c
        ss=[]
        for js in product(*(range(d+1) for d in dims)):
            a=sum(js); fac=prod(Q(u,v,q) for u,v,q in zip(dims,js,qs))
            scale=prod(q**v for q,v in zip(qs,js))
            for k in range(min(c,rank-a-1)+1):
                if not keep and k and not a:continue
                n=fac*Q(c,k,qs[0])*scale**(c-k)
                ss.append((rank-a-k,n,f(js,k,False)))
        return calc(rank,ss,top)
    return f(tuple(dims),c,True)
def gam(h):
    g=[];d=len(h)-1
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
near=1e10;best=None;tests=0;exact=0
def check(h,name):
    global near,best,tests,exact
    g=gam(h);d=len(g)-1;tests+=1
    a=(log(g[0])-log(g[-1]))/d
    rt=np.roots([exp(log(v)+i*a-log(g[0])) for i,v in reversed(list(enumerate(g)))])
    if max(abs(rt.imag)/(1e-100+abs(rt.real)))>1e-5:
        t=sp.Symbol("t"); f=sp.Poly.from_list(g[::-1],t)
        if sum(m for _,m in f.intervals())<d:
            print("EXACT HIT",name,h,g,flush=True);raise SystemExit
    if d==2:
        assert g[1]**2>=4*g[0]*g[2]; exact+=1
    z=sorted(abs(rt))
    cl=min(v/u-1 for u,v in zip(z,z[1:]))
    if cl<near:near=cl;best=name
print(glued([1,1],[2,2],1,True,3),flush=True)
start=time.monotonic()
while tests<7000 and time.monotonic()-start<225:
    t=rng.choice([2,2,2,3,3,4])
    dims=[rng.randint(1,7 if t<4 else 3) for _ in range(t)]
    c=rng.choice([1,1,1,2,3,4])
    if sum(dims)+c<5:continue
    primes=[2,3,7,23,101,1009,65537]
    qs=[rng.choice(primes) for _ in dims] if c==1 else [rng.choice(primes)]*t
    tr=rng.randint(5,min(sum(dims)+c,19))
    keep=rng.choice([True,False])
    check(glued(dims,qs,c,keep,tr),('glue',dims,qs,c,keep,tr))
print('tested',tests,'exact degree-two gamma checks',exact,'near',near,best)
```
