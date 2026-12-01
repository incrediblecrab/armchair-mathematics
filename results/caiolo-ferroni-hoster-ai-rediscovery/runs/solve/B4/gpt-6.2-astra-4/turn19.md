```python
from math import factorial, prod, floor
from itertools import product, combinations
from functools import cache
import numpy as np, time
@cache
def recipe(r):
    st=[s for s in range(1<<(r-2)) if not s&(s<<1)]
    ret=[]
    for t in st:
        c=[0]*((r-1)//2+1)
        for s in st:
            if s&t==t:c[s.bit_count()]+=(-1)**((s^t).bit_count())
        ls=[];u=0
        for j in range(1,r+1):
            ls.append((u,j))
            if t>>(j-1)&1:u=j
        ret.append((ls,c))
    return ret
@cache
def gamma(a):
    p=[0]
    for v in a:p.append(p[-1]+v)
    H=[0]*((len(a)-1)//2+1)
    for spans,c in recipe(len(a)):
        v=factorial(sum(a))*prod(a)//prod(p[j]-p[i] for i,j in spans)
        for k,b in enumerate(c):H[k]+=b*v
    return tuple(H)
@cache
def parts(n,k=1):
    if not n:return [()]
    return [(v,)+rest for v in range(k,n+1) for rest in parts(n-v,v)]
@cache
def pairtypes(n,first):
    if first:return [((1,n-1,n),)]
    return [tuple((a,n-a,D.count(a)) for a in sorted(set(D))) for D in parts(n) if len(D)>=2]
def grp(r,n,ds):
    for cuts in combinations(range(1,n),len(ds)-1):
        sizes=[v-u for u,v in zip((0,)+cuts,cuts+(n,))]
        if any(s<d for s,d in zip(sizes,ds)) or (ds[0]==1 and sizes[0]!=1):continue
        pats=[pairtypes(s,i==0) if d==2 else [((s,1),)] for i,(d,s) in enumerate(zip(ds,sizes))]
        for pat in product(*pats):
            h=[0]*((r-1)//2+1)
            for pieces in product(*pat):
                a=tuple(j for pc in pieces for j in pc[:-1]);w=prod(pc[-1] for pc in pieces)
                for k,v in enumerate(gamma(a)):h[k]+=v*w
            yield tuple(h)
def scan(n,r):
    for off in (0,1):
        ds=([1] if off else [])+[2]*((r-off)//2)+[1]*((r-off)%2)
        H=set(grp(r,n,ds));d=(r-1)//2
        L=np.full(d-1,-np.inf);U=np.full(d-1,np.inf)
        for h in H:
            rt=np.sort(np.roots(np.array(h[::-1],dtype=float)))
            if np.any(rt.imag):break
            L=np.maximum(L,rt[:-1]);U=np.minimum(U,rt[1:])
            if min(U-L)<=0:break
        else:
            den=10**7
            pp=[floor(den*(a+b)/2) for a,b in zip(L,U)]
            # Every grouped polynomial has the required alternating signs, exactly.
            assert all(h[0]>0 and h[-1]>0 and all((-1)**(d-i-1)*sum(v*p**j*den**(d-j) for j,v in enumerate(h))>0 for i,p in enumerate(pp)) for h in H)
            return len(H),off
    return None
t=time.time()
for n in range(5,17):
    a=[scan(n,r) for r in range(5,n+1)]
    print(n,a,"sec",round(time.time()-t,1),flush=True)
```

