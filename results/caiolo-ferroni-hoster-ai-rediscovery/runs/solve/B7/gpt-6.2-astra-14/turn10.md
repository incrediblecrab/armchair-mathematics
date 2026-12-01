```python
from math import comb,log
from functools import lru_cache
import random,numpy as np
from sympy import Poly,Symbol
@lru_cache(None)
def ga(n,k,q):
    return 1 if k==0 or k==n else ga(n-1,k-1,q)+q**k*ga(n-1,k,q)
def G(r,q,aff=False):
    return [(j,{i:(q**(j-i)*ga(j-1,i-1,q) if aff and i else ga(j,i,q)) for i in range(j)}) for j in range(r+1)]
def U(r,n):
    return [(j,{i:comb(j if j<r else n,i) for i in range(j)}) for j in range(r+1)]
def cut(A,r):
    ids=[i for i,(k,_) in enumerate(A) if k<r]+[len(A)-1]
    ix={a:b for b,a in enumerate(ids)}
    return [(min(r,A[j][0]),{ix[i]:c for i,c in A[j][1].items() if i in ix}) for j in ids]
def square(A,B):
    # Free product. Flat types in the lower part have boolean second
    # factor; some types can be included with zero frequency at the top.
    t=len(A)-1;R=A[t][0];S=B[-1][0];N=R+S
    out=[];idx={}
    for i,(r,c) in enumerate(A[:-1]):
        for k in range(N-r):
            idx[i,k]=len(out)
            d={idx[j,l]:n*comb(k,l) for j,n in (c|{i:1}).items() for l in range(k+1) if i!=j or l!=k}
            out.append((r+k,d))
    span=[];upper=[]
    for j,(s,d) in enumerate(B):
        size=int(s==1)+sum(n for l,n in d.items() if B[l][0]==1)
        span.append([comb(size,k)-sum(n*span[l][k] for l,n in d.items()) for k in range(N)])
        e={upper[l]:n for l,n in d.items()}
        for i,z in A[t][1].items():
            r=A[i][0]
            for k in range(R+s-r):
                a=z*sum(n*span[l][k] for l,n in (d|{j:1}).items() if k-B[l][0]<R-r)
                if a:e[idx[i,k]]=a
        upper.append(len(out));out.append((R+s,e))
    return out
@lru_cache(None)
def geom(d):return tuple((-1)**i*comb(d-i,i) for i in range(d//2+1))
def gp(A):
    F=[[1]]
    for j,(r,c) in enumerate(A[1:],1):
        p=[0]*((r-(j==len(A)-1))//2+1)
        for i,n in c.items():
            d=r-A[i][0];z=n*(-1)**(d-1);b=geom(d-(j==len(A)-1))
            for l,v in enumerate(F[i]):
                for h,w in enumerate(b):p[l+h]+=v*w*z
        F.append(p)
    return F[-1]
def gap(g):
    s=(log(g[0])-log(g[-1]))/(len(g)-1)
    v=np.exp([log(c)+i*s-log(g[0]) for i,c in enumerate(g)])
    z=np.roots(v[::-1]);u=max(abs(z.imag/z))
    return -float(u) if u>1.e-6 else float(min(np.diff(np.sort(np.log(abs(z))))))
random.seed(1769)
best={}
def geomat():
    r=random.randint(2,10)
    if random.randrange(3)==0:
        n=random.choice([r,r+5,r*2,101,1009]);return U(r,n),('U',r,n)
    q=random.choice([2,4,11,101,1009,65537]);a=random.randrange(2)
    return G(r,q,a),('G',r,q,a)
for j in range(2600):
    a,d=geomat();b,e=geomat()
    c=square(a,b)
    if c[-1][0]<5:continue
    for r in {random.randint(5,c[-1][0]),c[-1][0]}:
        g=gp(cut(c,r));s=gap(g)
        if r not in best or s<best[r][0]:best[r]=(s,d,e)
        if s<0:
            f=Poly.from_list(g[::-1],Symbol('t'))
            if sum(k for _,k in f.intervals())<f.degree():
                print("FOUND",r,d,e,g);raise SystemExit
print(best)
```
