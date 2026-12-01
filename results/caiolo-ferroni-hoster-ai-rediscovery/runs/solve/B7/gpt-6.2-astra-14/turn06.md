```python
from math import comb, log
from itertools import accumulate
from functools import lru_cache
import numpy as np, sympy as sp
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def G(n,q,aff=False):
    return [(j,{i:(q**(j-i)*ga(j-1,i-1,q) if aff and i else ga(j,i,q)) for i in range(j)}) for j in range(n+1)]
def trunc(A,r):
    ids=[i for i,(k,_) in enumerate(A) if k<r]+[len(A)-1]
    ix={a:b for b,a in enumerate(ids)}
    return [(min(r,A[j][0]),{ix[i]:c for i,c in A[j][1].items() if i in ix}) for j in ids]
def elong(A,k):
    R=A[-1][0]+k
    sizes=[(int(r==1)+sum(n for i,n in c.items() if A[i][0]==1)) for r,c in A]
    assert sizes[-1]>=R
    # Spanning subsets grouped by cardinality and by type of their closure.
    span=[]
    for j,(r,c) in enumerate(A):
        span.append([comb(sizes[j],s)-sum(n*span[i][s] for i,n in c.items()) for s in range(R)])
    out=[(j,{i:comb(j,i) for i in range(j)}) for j in range(R)]
    ix={}
    for j,(r,c) in enumerate(A):
        if sizes[j]<r+k:continue
        dct=c|{j:1}
        d={s:v for s in range(r+k) if (v:=sum(n*span[i][s] for i,n in dct.items() if s-A[i][0]<k))}
        for i,n in c.items():
            if i in ix:d[ix[i]]=d.get(ix[i],0)+n
        ix[j]=len(out)
        out.append((r+k,d))
    return out
def H(A):
    fs=[[1]]
    for r,c in A[1:]:
        diff=[0]*(r+2)
        for i,z in c.items():
            d=r-A[i][0]; m=(-1 if d%2==0 else 1)*z
            for k,v in enumerate(fs[i]):
                a=m*v;diff[k]+=a;diff[k+d+1]-=a
        fs.append(list(accumulate(diff[:-1])))
    h=fs[-1][:]
    for i,z in A[-1][1].items():
        m=(-1)**(r-A[i][0])*z
        for k,v in enumerate(fs[i]): h[k]+=m*v
    assert h[0]==0 and h[1:]==h[:0:-1]
    return h[1:]
def gamma(h):
    d=len(h)-1;g=[]
    for j in range(d//2+1):g.append(h[j]-sum(v*comb(d-2*k,j-k) for k,v in enumerate(g)))
    return g
def score(g):
    if len(g)<3:return 100
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    v=[np.exp(log(a)+i*s-log(g[0])) for i,a in enumerate(g)]
    roots=np.roots(v[::-1])
    if max(abs(x.imag/x) for x in roots)>1.e-6:return -max(abs(x.imag/x) for x in roots)
    return min(np.diff(np.sort(np.log(abs(roots)))))
best={}
for n in range(3,16):
    for q in (2,3,11,101,1009):
        for aff in (False,True):
            a=G(n,q,aff)
            for k in (1,2,3,5,8,11):
                if a[-1][1][1]<n+k:continue
                b=elong(a,k)
                for r in {max(2,n), max(2,n+k-2),n+k}:
                    h=H(trunc(b,r)); g=gamma(h); s=score(g)
                    if r not in best or s<best[r][0]:best[r]=(round(s,6),n,q,aff,k)
                    if s<0:
                        t=sp.Symbol('t');f=sp.Poly.from_list(g[::-1],t)
                        if sum(m for _,m in f.intervals())<f.degree():
                            print("FOUND",n,q,aff,k,r,h,g); raise SystemExit
print(best)
```
