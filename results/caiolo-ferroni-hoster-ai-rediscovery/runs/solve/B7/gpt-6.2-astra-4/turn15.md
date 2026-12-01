```python
from math import comb
from functools import lru_cache as memo
from collections import Counter
import sympy as sp,numpy as np,time
cache=memo(None)
@cache
def hypers(n,k,e,q):
    # n = nonsingular dimension, k = radical dimension, e = quadratic character of det
    c=Counter();sign=(-1)**((q-1)//2)
    if k:c[n,k-1,e]+=q**n*((q**k-1)//(q-1))
    if n:
        s=sign**(n//2)*e
        zero=q**(n-1)+(0 if n%2 else (q-1)*s*q**(n//2-1))
        if zero>1:c[n-2,k+1,sign*e]+=(zero-1)//(q-1)
        for t in (1,-1):
            w=(q**(n-1)+s*t*q**(n//2)) if n%2 else (q**(n-1)-s*q**(n//2-1))
            if w:c[n-1,k,e*t]+=w//2
    assert sum(c.values())==(q**(n+k)-1)//(q-1)
    return c
@cache
def lower(n,k,e,q):
    rows=[{} for _ in range(n+k+1)]
    rows[-1]={(n,k,e):1}
    for j in range(n+k-1,-1,-1):
        a=Counter()
        for typ,v in rows[j+1].items():
            for t,w in hypers(*typ,q).items():a[t]+=v*w
        d=(q**(n+k-j)-1)//(q-1)
        assert all(w%d==0 for w in a.values())
        rows[j]={t:v//d for t,v in a.items()}
    return rows
def spans(n,k,e,q,mask):
    if not n:return bool(mask&1) or not k
    if mask&2 and (n>=2 or e==1):return True
    if mask&4 and (n>=2 or e==-1):return True
    return mask&1 and (n>=3 or n==2 and (-1)**((q-1)//2)*e==1)
@cache
def FH(n,k,e,q,mask,r):
    if not r:return (1,),(1,)
    f=[0]*(r+1);p=[0]*r
    for j,L in enumerate(lower(n,k,e,q)[:r]):
        row=[0]*(j+1)
        for t,w in L.items():
            if spans(*t,q,mask):
                for i,c in enumerate(FH(*t,q,mask,j)[0]):row[i]+=w*c
        gap=r-j;sg=(-1)**(gap-1);s=0
        for i in range(r+1):
            if i<=j:s+=sg*row[i]
            if i>gap:s-=sg*row[i-gap-1]
            f[i]+=s
            if i<r:p[i]+=s-(sg*row[i-gap] if i>=gap else 0)
    assert p==p[::-1]
    return tuple(f),tuple(p)
def gam(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def run():
    start=time.time();best=(1,None);tested=0
    for q in [5,7,31,257,1021]:
        for d in range(5,25):
            for n in range(2,d+1):
                for e in [1,-1]:
                    for mask in [1,2,3,6]:
                        if not spans(n,d-n,e,q,mask):continue
                        for r in range(max(5,d-2),d+1):
                            z=(n,d-n,e,q,mask,r);h=FH(*z)[1];g=gam(h);tested+=1
                            roots=np.roots([c/g[0] for c in g[::-1]])
                            if any(abs(x.imag/x.real)>1e-6 for x in roots):
                                p=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
                                if any(v.count_roots(-sp.oo,0)<v.degree() for v,_ in p.sqf_list()[1]):
                                    print("FOUND quadric",z,h,g);return
                            a=sorted(abs(x) for x in roots); sep=min((v-t)/(v+t) for t,v in zip(a,a[1:]))
                            if sep<best[0]:best=sep,z
            if time.time()-start>160:print("partial",tested,best);return
        lower.cache_clear();FH.cache_clear();hypers.cache_clear()
    print("checked",tested,"best",best)
run()
```
