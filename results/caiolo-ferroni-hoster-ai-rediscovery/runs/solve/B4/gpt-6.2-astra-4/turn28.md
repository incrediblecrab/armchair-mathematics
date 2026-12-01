```python
from math import comb, factorial, prod, floor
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
    w=factorial(sum(a))*prod(a)
    for spans,c in recipe(len(a)):
        v=w//prod(p[j]-p[i] for i,j in spans)
        for k,b in enumerate(c):H[k]+=b*v
    return tuple(H)
@cache
def parts(n,k=1):
    if not n:return [()]
    return [(v,)+rest for v in range(k,n+1) for rest in parts(n-v,v)]
@cache
def patterns(s,d,first):
    if d==1:return [((s,1),)] if not first or s==1 else []
    if d==2:
        if first:return [((1,s-1,s),)]
        return [tuple((a,s-a,D.count(a)) for a in sorted(set(D))) for D in parts(s) if len(D)>=2]
    assert d==3 and first
    ans=[]
    for L in range(2,s):
        def hist(k,m,e,h):
            if k<=2:
                yield h+([(2,m)] if m else [])
                return
            for b in range(1+min(m//comb(k,2),e//comb(k-1,2))):
                yield from hist(k-1,m-b*comb(k,2),e-b*comb(k-1,2),h+([(k,b)] if b else []))
        for h in hist(min(L,s-L+1),comb(s,2)-comb(L,2),comb(s-L,2),[(L,1)]):
            ans.append(tuple((1,k-1,s-k,k*b) for k,b in h))
    return ans
def grouped(r,n,ds):
    for cuts in combinations(range(1,n),len(ds)-1):
        sizes=[v-u for u,v in zip((0,)+cuts,cuts+(n,))]
        if any(s<d for s,d in zip(sizes,ds)):continue
        pats=[patterns(s,d,i==0) for i,(d,s) in enumerate(zip(ds,sizes))]
        for pat in product(*pats):
            h=[0]*((r-1)//2+1)
            for pieces in product(*pat):
                a=tuple(j for pc in pieces for j in pc[:-1]);w=prod(pc[-1] for pc in pieces)
                for k,v in enumerate(gamma(a)):h[k]+=v*w
            yield tuple(h)
def scan(r,n,ds):
    d=(r-1)//2
    L=np.full(d-1,-np.inf);U=np.full(d-1,np.inf);H=set()
    for h in grouped(r,n,ds):
        if h in H:continue
        H.add(h)
        rt=np.sort(np.roots(np.array(h[::-1],dtype=float)))
        if np.any(rt.imag):return
        L=np.maximum(L,rt[:-1]);U=np.minimum(U,rt[1:])
        if min(U-L)<=0:return
    den=10**8
    pp=[floor(den*(a+b)/2) for a,b in zip(L,U)]
    assert all(h[0]>0 and h[-1]>0 and all((-1)**(d-i-1)*sum(v*p**j*den**(d-j) for j,v in enumerate(h))>0 for i,p in enumerate(pp)) for h in H)
    return len(H)
t0=time.time()
for n in range(17,21):
    out=[]
    for r in range(5,n+1):
        t=r-3; seqs=[(3,)+(2,)*(t//2)+(1,)*(t%2), (3,)+(1,)*(t%2)+(2,)*(t//2)]
        for off in (0,1):
            seqs.append((1,)*off+(2,)*((r-off)//2)+(1,)*((r-off)%2))
        if (r-3)%2:
            for j in range(1,(r-3)//2):
                seqs.append((3,)+(2,)*j+(1,)+(2,)*((r-3)//2-j))
        for ds in dict.fromkeys(seqs):
            v=scan(r,n,ds)
            if v:break
        out.append((r,''.join(map(str,ds)) if v else '-',v))
        if time.time()-t0>215:break
    print(n,out,'sec',round(time.time()-t0),flush=True)
    if time.time()-t0>215:break
```
