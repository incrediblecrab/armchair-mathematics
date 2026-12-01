```python
from math import comb
from functools import lru_cache as memo
from fractions import Fraction
import sympy as sp, numpy as np, time
cache=memo(None)
@cache
def G(n,k,q):
    if k<0 or k>n:return 0
    if k==0 or k==n:return 1
    return G(n-1,k-1,q)+q**k*G(n-1,k,q)
@cache
def N(d,q,aff):
    return (q**d-1)//(q-1) if not aff else (q**(d-1) if d else 0)
@cache
def W(d,h,q,aff):
    if not aff:return G(d,h,q)
    return 1 if h==0 else q**(d-h)*G(d-1,h-1,q)
@cache
def span(d,j,q,aff):
    if d>j or j>N(d,q,aff):return 0
    return comb(N(d,q,aff),j)-sum(W(d,h,q,aff)*span(h,j,q,aff) for h in range(d))
@cache
def FH(d,k,q,aff,cut):
    # q=0: Boolean on d elements. Otherwise truncate a k-fold elongation to rank cut.
    if not cut:return (1,),(1,)
    f=[0]*(cut+1);p=[0]*cut
    for j in range(cut):
        if not q: wt=comb(d,j);extra=()
        else:
            wt=sum(W(d,h,q,aff)*span(h,j,q,aff) for h in range(max(0,j-k+1),min(j,d)+1))
            h=j-k
            extra=() if h<0 or N(h,q,aff)<j else ((W(d,h,q,aff),FH(h,k,q,aff,j)[0]),)
            if j==0 and k==0 and d>0:extra=((1,(1,)),)
        row=[0]*(j+1)
        for m,v in (((wt,FH(j,0,0,0,j)[0]),) if wt else ())+extra:
            for i,c in enumerate(v):row[i]+=m*c
        gap=cut-j; s=(-1)**(gap-1); acc=0
        for i in range(cut+1):
            if i<=j: acc+=s*row[i]
            if i>gap:acc-=s*row[i-gap-1]
            f[i]+=acc
            if i<cut:p[i]+=acc-(s*row[i-gap] if i>=gap else 0)
    assert p==p[::-1]
    return tuple(f),tuple(p)
def gam(p):
    d=len(p)-1;g=[]
    for j in range(d//2+1):g.append(p[j]-sum(v*comb(d-2*i,j-i) for i,v in enumerate(g)))
    return g
def search():
    best=(1,None); n=0; start=time.time()
    for q in [2,3,7,31,1024,65537]:
        for d in range(2,14):
            for aff in [False,True]:
                for k in range(min(10,N(d,q,aff)-d)+1):
                    for r in range(max(5,d+k-6),d+k+1):
                        p=FH(d,k,q,aff,r)[1]
                        g=gam(p); n+=1
                        roots=np.roots([c/g[0] for c in g[::-1]])
                        if any(abs(x.imag/x.real)>1e-6 for x in roots):
                            t=sp.Symbol('t');f=sp.Poly.from_list(g[::-1],t)
                            if any(b.count_roots(-sp.oo,0)<b.degree() for b,e in f.sqf_list()[1]):
                                print("FOUND elongation",q,d,k,aff,r,p,g);return
                        s=sorted(abs(x) for x in roots)
                        sep=min((v-u)/(u+v) for u,v in zip(s,s[1:]))
                        if sep<best[0]:best=(sep,(q,d,k,aff,r))
        if time.time()-start>175:break
    print("elongations checked",n,"best",best)
print("test",FH(3,0,2,False,3)[1],FH(3,1,2,False,4)[1])
search()
```
