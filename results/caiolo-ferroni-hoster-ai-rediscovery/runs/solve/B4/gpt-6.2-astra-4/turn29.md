```python
from math import factorial, prod, floor, ceil
from fractions import Fraction
from itertools import combinations, product
from functools import cache
import numpy as np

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
        v,rem=divmod(w,prod(p[j]-p[i] for i,j in spans))
        assert not rem
        for k,b in enumerate(c):H[k]+=b*v
    return tuple(H)
@cache
def parts(n,k=1):
    if not n:return [()]
    return [(v,)+rest for v in range(k,n+1) for rest in parts(n-v,v)]
@cache
def choices(s,d,first):
    if d==1:return [((s,1),)] if not first or s==1 else []
    if first:return [((1,s-1,s),)]
    return [tuple((a,s-a,D.count(a)) for a in sorted(set(D))) for D in parts(s) if len(D)>=2]
def group(r,n,off):
    ds=[1]*off+[2]*((r-off)//2)+[1]*((r-off)%2)
    for cuts in combinations(range(1,n),len(ds)-1):
        sizes=[v-u for u,v in zip((0,)+cuts,cuts+(n,))]
        if any(s<d for s,d in zip(sizes,ds)):continue
        pats=[choices(s,d,i==0) for i,(d,s) in enumerate(zip(ds,sizes))]
        for pat in product(*pats):
            h=[0]*((r-1)//2+1)
            for pieces in product(*pat):
                a=tuple(j for pc in pieces for j in pc[:-1]);w=prod(pc[-1] for pc in pieces)
                for k,v in enumerate(gamma(a)):h[k]+=v*w
            yield tuple(h)
for r in range(5,17):
    d=(r-1)//2
    for off in ([1,0] if r in (7,8) else [0,1]):
        H={h for n in range(r,17) for h in group(r,n,off)}
        L=np.full(d-1,-np.inf);U=np.full(d-1,np.inf)
        for h in H:
            rt=np.sort(np.roots(np.array(h[::-1],dtype=float)))
            if np.any(rt.imag):break
            L=np.maximum(L,rt[:-1]);U=np.minimum(U,rt[1:])
            if min(U-L)<=0:break
        else:
            pp=[]
            for l,u in zip(L,U):
                for den in range(1,100000):
                    lo=floor(den*l)+1;hi=ceil(den*u)-1
                    if lo<=hi:
                        num=max(lo,min(hi,-1))
                        pp.append(Fraction(num,den));break
            assert len(pp)==d-1 and all(v<0 for v in pp) and pp==sorted(pp)
            assert all(h[0]>0 and h[-1]>0 and all((-1)**(d-i-1)*sum(v*p.numerator**j*p.denominator**(d-j) for j,v in enumerate(h))>0 for i,p in enumerate(pp)) for h in H)
            print(r,off,len(H),','.join(map(str,pp)),flush=True);break
    else:print("NO COMMON WITNESS",r,flush=True)
```

