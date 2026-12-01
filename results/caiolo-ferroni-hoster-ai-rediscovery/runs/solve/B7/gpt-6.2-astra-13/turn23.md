```python
from math import comb, sqrt, floor
from itertools import combinations
from functools import cache
from fractions import Fraction
import numpy as np
@cache
def Z(k):
    return tuple((-1)**i*comb(k-i,i) for i in range(1+k//2))
def flag(s):
    r=len(s)-1; g=[None]*(r+1); D=[1]*(r+1)
    for j in range(1,r+1):
        for i in range(j):
            D[i]*=comb(s[j]-s[i]-1,s[j]-s[j-1]-1)
        p=[D[0]*z for z in Z(j-1)]
        for i in range(1,j-1):
            m=comb(s[j],s[i])*D[i]
            for k,v in enumerate(Z(j-i-2)):
                for l,f in enumerate(g[i]):
                    p[k+l+1]+=m*v*f
        g[j]=p
    return tuple(g[r])
def evalat(p,v):
    a,b=v.numerator,v.denominator
    return sum(c*(-a)**i*b**(len(p)-1-i) for i,c in enumerate(p))
for r in range(5,16):
    bound=15
    polys=[[] for n in range(16)]
    for n in range(r,16):
        for seq in combinations(range(2,n),r-2):
            polys[n].append(flag((0,1,*seq,n)))
    while bound>=r:
        P=sum(polys[:bound+1],[]);roots=np.array([sorted(-np.roots(p[::-1])) for p in P])
        assert not np.iscomplexobj(roots)
        V=[]
        for a,b in zip(np.max(roots,axis=0)[:-1],np.min(roots,axis=0)[1:]):
            if a>=b:break
            for den in range(1,100000):
                num=floor(a*den)+1
                if num<b*den:break
            V.append(Fraction(num,den))
        if len(V)==(r-1)//2-1:
            assert all(p[0]>0 and p[-1]>0 and all((-1)**j*evalat(p,v)>0 for j,v in enumerate(V,1)) for p in P)
            print("r,n,number of compositions,separators",r,bound,len(P),[str(a) for a in V],flush=True);break
        bound-=1
```
