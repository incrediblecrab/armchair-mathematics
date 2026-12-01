```python
from pathlib import Path
p = Path("dc_search.py")
p.write_text('''
from math import comb
from functools import lru_cache
import numpy as np
from itertools import product
from fractions import Fraction

@lru_cache(None)
def gauss(n,k,q):
    if k<0 or k>n: return 0
    if k==0 or k==n: return 1
    if q==1: return comb(n,k)
    return gauss(n-1,k-1,q)+q**k*gauss(n-1,k,q)

# Types of flats ordered by rank. Row i of Z counts subflats of each type.
def geometry(n,q=1,r=None):
    if r is None: r=n
    ranks=list(range(r+1))
    Z=[[gauss(i if i<r else n,j,q) if j<i else int(j==i) for j in ranks] for i in ranks]
    return ranks,Z

def trunc(P,r):
    a,Z=P
    if r>=a[-1]: return P
    ix=[i for i,d in enumerate(a) if d<r]+[len(a)-1]
    return [min(a[i],r) for i in ix], [[Z[i][j] for j in ix] for i in ix]

def dsum(P,Q,r=None):
    a,A=P; b,B=Q
    if r is None: r=a[-1]+b[-1]
    ids=[(i,j) for i in range(len(a)) for j in range(len(b)) if a[i]+b[j]<r]
    ids.sort(key=lambda t:a[t[0]]+b[t[1]])
    ids.append((len(a)-1,len(b)-1))
    return ([a[i]+b[j] for i,j in ids[:-1]]+[r],
            [[A[i][k]*B[j][l] for k,l in ids] for i,j in ids])

def calc(P,aug=False):
    ranks,Z=P
    hs=[]; mu=[]
    for i,d in enumerate(ranks):
        z=Z[i]; m=[0]*(i+1);m[i]=1
        for k in range(i):
            if z[k]:
                mk=mu[k]
                for j,v in enumerate(mk):
                    m[j]-=z[k]*v
        mu.append(m)
        h=[abs(m[0])]+[0]*max(0,d-1)
        for j in range(i):
            v=abs(m[j]);gap=d-ranks[j]
            if v and gap>=2:
                for k,coef in enumerate(hs[j]):
                    for t in range(1,gap):
                        h[k+t]+=v*coef
        assert h==h[::-1]
        hs.append(h)
    h=hs[-1]
    if aug:
        h=h+[0]
        for j in range(len(hs)-1):
            t=ranks[-1]-ranks[j]
            for k,c in enumerate(hs[j]): h[t+k]+=abs(mu[-1][j])*c
    return h

def gamma(h):
    d=len(h)-1; g=[]
    for i in range(d//2+1):
        g.append(h[i]-sum(c*comb(d-2*j,i-j) for j,c in enumerate(g)))
    return g

def score(g):
    g=g[:]
    while g and g[-1]==0:g.pop()
    if len(g)<=2:return 0.
    if len(g)==3:
        return (4*g[0]*g[2]-g[1]**2)/g[1]**2
    # scale to make endpoint coefficients equal before finding roots
    import math
    v=(math.log(g[0])-math.log(g[-1]))/(len(g)-1)
    co=[math.exp(math.log(x)-math.log(g[0])+i*v) if x else 0 for i,x in enumerate(g)]
    roots=np.roots(co[::-1])
    if max(abs(x.imag) for x in roots)>0:
        return max(abs(x.imag)/abs(x) for x in roots)
    roots=np.sort(roots.real)
    return -min((y-x)/abs(x) for x,y in zip(roots,roots[1:]))

def data(P):
    h=calc(P);g=gamma(h);return score(g),g
''')
from dc_search import *
print("rank-5 PG:", [(q,data(geometry(5,q))) for q in (2,7,101)])
print("truncated direct sum:", data(dsum(geometry(4,3),geometry(4,1),6)))
```

