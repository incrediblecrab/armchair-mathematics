```python
from math import comb
from fractions import Fraction
from functools import lru_cache
import numpy as np

# Every flag count below a hyperplane depends only on the largest
# proper rank in the flag and on a multinomial coefficient.
def coefficients(r):
    L=1<<(r-1); k=(r-1)//2
    W=[[0]*L for _ in range(k+1)]
    for s in range(L//2):
        if not s&(s>>1):W[s.bit_count()][L-1-s]=1
    for row in W:
        for i in range(r-1):
            b=1<<i
            for s in range(L):
                if not s&b:row[s]-=row[s+b]
    C=[[[0]*(r-1) for _ in range(2)] for _ in W]
    for s in range(L):
        H=int(s>=L//2);u=s%(L//2);j=u.bit_length();z=1
        while u:
            i=u.bit_length();u-=1<<(i-1);z*=comb(i,u.bit_length())
        for l,row in enumerate(W):C[l][H][j]+=z*row[s]
    return C
def family(r):
    C=coefficients(r);k=(r-1)//2
    def gam(n,h):
        return [sum((comb(h,r-1)*comb(n,i)*u+comb(n,r-1)*comb(h,i)*v)
                  for i,(u,v) in enumerate(zip(A,B))) for A,B in C]
    # Forward-difference table in a=n-h-1, b=h-(r-1).
    def diffs(row):
        while row:
            yield row[0];row=[b-a for a,b in zip(row,row[1:])]
    grid=[[gam(a+b+r,b+r-1) for b in range(2*r-2)] for a in range(r)]
    columns=[]
    for j in range(k+1):
        p=[list(diffs([v[j] for v in row])) for row in grid]
        columns.append([c for row in zip(*p) for c in diffs(row)])
    Cnew=[g for g in zip(*columns) if any(g)]
    def cert(z,j):
        return all((-1)**j*sum(c*z.numerator**i*z.denominator**(k-i) for i,c in enumerate(g))>=0
                   for g in Cnew) and (-1)**j*sum(c*z.numerator**i*z.denominator**(k-i) for i,c in enumerate(Cnew[0]))>0
    bounds=[[-float('inf'),0] for _ in range(k-1)]
    for g in Cnew:
        gs=list(g)
        while gs and not gs[-1]:gs.pop()
        if not gs:continue
        if not gs[0]:continue
        roots=np.roots([c/gs[0] for c in gs[::-1]])
        if np.max(abs(roots.imag),initial=0)>1e-6:continue
        roots=sorted(roots.real,reverse=True)+[-float('inf')]*(k+1-len(roots))
        for i,b in enumerate(bounds):
            b[0]=max(b[0],roots[i+1]);b[1]=min(b[1],roots[i])
    S=[]
    for i,(l,u) in enumerate(bounds):
        if not l<u:break
        v=Fraction((l+u)/2 if np.isfinite(l) else 2*u)
        for den in range(1,1000):
            z=v.limit_denominator(den)
            if l<z<u and cert(z,i+1):S.append(z);break
    print("rank",r,"coefficient polynomials",len(Cnew),"separators:",list(map(str,S)),
          "all signs certified:",len(S)==k-1,flush=True)
for r in range(5,16):family(r)
```
