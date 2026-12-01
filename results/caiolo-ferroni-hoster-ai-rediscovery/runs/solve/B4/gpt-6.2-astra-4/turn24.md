```python
from math import comb,log,prod
from functools import cache
from collections import Counter
from itertools import product
import numpy as np, sympy as sp,time
z=sp.Symbol("z")
@cache
def K(d):return tuple((-1)**(d+i+1)*comb(d-i,i) for i in range(d//2+1))
def S(a):return tuple(sorted(x for x in a if x))
# c multipartite block sizes, u universal vertices; every vertex has its coordinate axis.
@cache
def partitions(c,u):
    if not c and not u:return {((),0):1}
    w=Counter()
    for a in product(*(range(v+1) for v in c)):
        for t in range(u+1):
            n=sum(a)+t
            if not n or (sum(x>0 for x in a)<2 and not t and n>1):continue
            if c and not a[0] or not c and not t:continue
            nr=prod(comb(b-(i==0),l-(i==0)) for i,(l,b) in enumerate(zip(a,c)))
            nr*=comb(u-(not c),t-(not c))
            # Must retain the identity of singleton parts; use a labeled recursion instead below
    return w
@cache
def counts(c,u,m): # partitions into m connected blocks of size >=2; singletons chosen separately
    if not m:return int(not(sum(c)+u))
    if sum(c)+u<2*m:return 0
    val=0
    for a in product(*(range(v+1) for v in c)):
        for t in range(u+1):
            n=sum(a)+t
            if n<2 or (sum(x>0 for x in a)<2 and not t):continue
            if c and not a[0] or not c and not t:continue
            nr=prod(comb(b-(i==0),l-(i==0)) for i,(l,b) in enumerate(zip(a,c)))
            nr*=comb(u-(not c),t-(not c))
            val+=nr*counts(S(b-l for b,l in zip(c,a)),u-t,m-1)
    return val
def setup(q):
    @cache
    def flats(c,u):
        w=Counter()
        for a in product(*(range(v+1) for v in c)):
            for t in range(u+1):
                # a,t singletons kept; pick non-singleton vertices, other vertices -> zero.
                v=prod(comb(b,l) for l,b in zip(a,c))*comb(u,t)
                d=tuple(b-l for l,b in zip(a,c))
                for b in product(*(range(vv+1) for vv in d)):
                    for j in range(u-t+1):
                        vv=v*prod(comb(n,k) for k,n in zip(b,d))*comb(u-t,j)
                        n=sum(b)+j
                        for m in range(n//2+1):
                            v2=counts(S(b),j,m)
                            if v2:w[S(l for l in a if l>1),t+m+sum(l==1 for l in a)]+=vv*v2*q**(n-m)
        return w
    @cache
    def F(c,u,R):
        # gamma of F*(new top) for truncated interval
        if not R:return (1,1)[:1] # rank 1 augmented dual = 1+x has gamma (1)
        n=sum(c)+u;out=list(K(R+1))
        for (cc,v),mult in flats(c,u).items():
            d=n-sum(cc)-v
            if not 0<d<R:continue
            for i,b in enumerate(F(cc,v,R-d)):
                for j,a in enumerate(K(d)):out[i+j]+=mult*a*b
        for j,a in enumerate(K(R)):out[j]+=a
        assert out[0]==0
        return tuple(out)
    return lambda c,u,R:F(c,u,R)[1:]
def score(g):
    h=np.array([log(v) for v in g]);h-=h[0];h-=np.arange(len(g))*h[-1]/(len(g)-1)
    a=np.roots(np.exp(h[::-1]))
    if np.any(np.abs(a.imag)>1.e-7*np.maximum(1e-250,abs(a))):
        p=sp.Poly.from_list(g[::-1],z).sqf_part()
        if p.count_roots(-sp.oo,0)<p.degree():return 2
        return 0
    a=sorted(abs(a))
    return max(4*(u/v)/(1+u/v)**2 for u,v in zip(a,a[1:]) if v)
def parts(n,k=2):
    if not n:yield ()
    for i in range(k,n+1):
        for a in parts(n-i,i):yield (i,)+a
t0=time.time();best={};ct=0
for q in [2,257,2**32,1]:
    H=setup(q)
    for n in range(5,15):
        for u in range(n+1):
            for c in parts(n-u):
                for R in range(max(5,n-3),n+1):
                    g=H(c,u,R);v=score(g);ct+=1
                    if v>1:print('FOUND',q,c,u,R,g);raise SystemExit
                    if R not in best or v>best[R][0]:best[R]=(v,q,c,u)
        if time.time()-t0>235:break
    if time.time()-t0>235:break
print(ct,best)
```
