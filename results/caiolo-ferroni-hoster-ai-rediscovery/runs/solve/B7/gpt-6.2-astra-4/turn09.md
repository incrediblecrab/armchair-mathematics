```python
from math import comb
from functools import lru_cache
import numpy as np, sympy as sp, time
cache=lru_cache(None)
@cache
def G(n,k,q):
    if not 0<=k<=n:return 0
    if not k or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def W(a,t,h,i,q,Q):
    # Q-subspaces of dimension h meeting the distinguished F_q^t in q-dimension i.
    return G(t,i,q)*sum((-1)**d*q**comb(d,2)*G(t-i,d,q)*G(a-i-d,h-i-d,Q)
                          for d in range(min(t,h)-i+1))
@cache
def fh(a,b,t,q,Q,cut):
    # PG(a-1,Q) plus PG(b-1,q) sharing t independent coordinate directions.
    if not cut:return (1,),(1,)
    f=[0]*(cut+1);p=[0]*cut
    for k in range(cut):
        row=[0]*(k+1)
        for h in range(max(0,k-b+t),min(k,a)+1):
            j=k-h
            for i in range(min(h,t)+1):
                m=W(a,t,h,i,q,Q)*G(b-t,j,q)*q**((t-i)*j)
                if not m:continue
                assert m>0
                for l,c in enumerate(fh(h,i+j,i,q,Q,k)[0]):row[l]+=m*c
        gap=cut-k; sign=(-1)**(gap-1);acc=0
        for l in range(cut+1):
            if l<=k:acc+=row[l]*sign
            if l>gap:acc-=row[l-gap-1]*sign
            f[l]+=acc
            if l<cut:p[l]+=acc-(row[l-gap]*sign if l>=gap else 0)
    assert p==p[::-1] and f==f[::-1]
    return tuple(f),tuple(p)
def gamma(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):g.append(p[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def search():
    n=0;best=(1,None);start=time.time()
    for q,e in [(2,2),(2,8),(3,3),(16,2),(256,2),(256,3),(32,5),(2,24),(7,7)]:
        Q=q**e
        for r in range(5,16):
            for a in range(2,r):
                for t in range(1,a+1):
                    b=r-a+t
                    for k in range(max(5,r-3),r+1):
                        z=(a,b,t,q,Q,k);g=gamma(fh(*z)[1]);n+=1
                        roots=np.roots([c/g[0] for c in g[::-1]])
                        if any(abs(x.imag/x.real)>1e-6 for x in roots):
                            f=sp.Poly.from_list(g[::-1],sp.Symbol('t'))
                            if any(v.count_roots(-sp.oo,0)<v.degree() for v,_ in f.sqf_list()[1]):
                                print("FOUND",z,fh(*z)[1],g);return
                        s=sorted(abs(x) for x in roots)
                        gap=min((v-u)/(u+v) for u,v in zip(s,s[1:]))
                        if gap<best[0]:best=gap,z
                if time.time()-start>160:print("partial",n,best);return
        fh.cache_clear();W.cache_clear()
    print("checked",n,"best",best)
search()
```
