```python
from math import comb,log
from functools import lru_cache
import random,numpy as np
from itertools import product
from fractions import Fraction
def B(n):return [(j,{i:comb(j,i) for i in range(j)}) for j in range(n+1)]
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def G(n,q,aff=False):
    return [(j,{i:(q**(j-i)*ga(j-1,i-1,q) if aff and i else ga(j,i,q)) for i in range(j)}) for j in range(n+1)]
def trunc(A,r):
    ids=[i for i,(k,_) in enumerate(A) if k<r]+[len(A)-1]
    ix={a:b for b,a in enumerate(ids)}
    return [(min(r,A[j][0]),{ix[i]:c for i,c in A[j][1].items() if i in ix}) for j in ids]
def prod(A,B,r):
    ids=[(i,j) for i,(k,_) in enumerate(A) for j,(l,_) in enumerate(B) if k+l<r]+[(len(A)-1,len(B)-1)]
    ix={a:b for b,a in enumerate(ids)}
    return [(min(r,A[i][0]+B[j][0]),{ix[h,l]:c*d for h,c in (A[i][1]|{i:1}).items() for l,d in (B[j][1]|{j:1}).items() if (h,l) in ix and (h,l)!=(i,j)}) for i,j in ids]
def H(A):
    fs=[[1]]
    for r,c in A[1:]:
        diff=[0]*(r+2)
        for i,z in c.items():
            d=r-A[i][0]; m=(-1 if d%2==0 else 1)*z
            for k,v in enumerate(fs[i]):
                a=m*v;diff[k]+=a;diff[k+d+1]-=a
        f=[]; v=0
        for a in diff[:-1]:
            v+=a; f.append(v)
        fs.append(f)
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
def U(r,n):
    return B(r)[:-1]+[(r,{i:comb(n,i) for i in range(r)})]
random.seed(146)
best={}
for r in (5,6,7,9,13):
    for q in (2,11,101,1009):
        g=gamma(H(G(r,q)))
        print(r,q,[round(float(Fraction(a*q**i,g[0])),3) for i,a in enumerate(g)],round(score(g),4))
def geom():
    r=random.randint(2,9);q=random.choice([2,3,7,101,1009]);t=random.randrange(3)
    if t<2:return G(r,q,t),("geom",r,q,t)
    n=random.choice([r,r+1,r+5,3*r,107,1009])
    return U(r,n),("uniform",r,n)
for _ in range(2400):
    a,d=geom(); 
    for j in range(random.randint(1,3)):
        b,e=geom()
        r=random.randint(5,min(15,a[-1][0]+b[-1][0])) if a[-1][0]+b[-1][0]>=5 else a[-1][0]+b[-1][0]
        if len(a)*len(b)>1300:break
        a=prod(a,b,r);d=(d,e,r)
        g=gamma(H(a));s=score(g)
        if r not in best or s<best[r][0]:best[r]=(s,d)
        if s<0: print('CANDIDATE',d,g);raise SystemExit
print(best)
```

